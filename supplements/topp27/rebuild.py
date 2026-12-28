"""One worker by default. Writes an independently rebuildable checkpoint after each successful module."""
import argparse, hashlib, json, os, subprocess, sys, shutil, time
from tools.serial import turn, run414
from graphlib import TopologicalSorter
from pathlib import Path
cfg=argparse.ArgumentParser(description=__doc__)
cfg.add_argument('--mathlib',type=Path,required=True)
cfg.add_argument('--lean',type=Path,required=True)
cfg.add_argument('--base',type=Path,default=Path(__file__).parent/'baseline')
cfg.add_argument('--out',type=Path,default=Path(__file__).parent/'work'/'v414')
cfg.add_argument('--resume',action='store_true',help='Use only checkpoints written by this run in a trusted directory')
args=cfg.parse_args()
base=args.base.resolve()
out=args.out.resolve()
lean=args.lean.resolve()
mathlib=args.mathlib.resolve()
sys.path[:0]=[str(base/'formal'),str(base)]
import audit, replay_targets as replay
replay.verify_manifest()
def require(v,m):
    if not v: raise ValueError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
require(subprocess.check_output([lean,'--short-version'],text=True).strip()=='4.14.0','Lean version')
mods=audit.discover()
want={s['name']:s for s in json.loads((base/'formal/audit-report.json').read_bytes())['modules']}
graph,_=audit.plan(mods,False)
require(mods.keys()==want.keys(),'source selection')
libs=audit.mathlib_paths(mathlib)
obj=out/'olean'
obj.mkdir(parents=True,exist_ok=args.resume)
src=out/'src'
src.mkdir(parents=True,exist_ok=args.resume)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,*libs])))
env.pop("LEAN_SRC_PATH",None)
env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
for n,m in mods.items():
    require(hashlib.sha256(m.raw).hexdigest()==want[n]['sha256'],n)
    (src/m.path).write_bytes(m.raw)
ledger=out/'ledger.json'
done=json.loads(ledger.read_bytes()) if ledger.exists() and args.resume else {}
def memory():
    if os.name!='nt':return 100000
    import ctypes
    class Stats(ctypes.Structure):
        _fields_=[('size',ctypes.c_ulong),('load',ctypes.c_ulong)]+[(n,ctypes.c_ulonglong) for n in 'abcdefg']
    info=Stats()
    info.size=ctypes.sizeof(info)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(info)):return 100000
    return info.d / (1024**2)
rebuilt=set()
def build_one(n):
    # Optional per-process Windows commitment cap. The command, diagnostic
    # checker and reference record are the same as in the pinned audit.build.
    gate=os.environ.get('TOPP_MEMORY_GATE')
    cap=os.environ.get('TOPP_BASE_LIMIT')
    if not gate or not cap:
        with turn(2400):
            return audit.build(str(lean),env,src,obj,mods[n])
    m=mods[n]
    target=obj/m.path.with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    command=[str(lean),'-j1','--json','-DwarningAsError=true','-o',str(target),m.path.as_posix()]
    proc=run414(command,cwd=src,env=env,capture_output=True,encoding='utf-8')
    items=audit.check_report(m,proc)
    require(target.is_file(),m.name+' missing compiled output')
    free=sum(not item['axioms'] for item in items)
    return {'name':m.name,'imports':m.imports,'sha256':hashlib.sha256(m.raw).hexdigest(),
            'selected':len(items),'axiom_free':free,'standard':len(items)-free,'declarations':items}
for n in TopologicalSorter({n:sorted(v) for n,v in sorted(graph.items())}).static_order():
    target=obj/(n+'.olean')
    if n in done and not set(graph[n])&rebuilt and target.is_file() and sha(target)==done[n]:continue
    for attempt in range(6):
        while memory()<2100:time.sleep(3)
        try:
            record=build_one(n)
        except ValueError as err:
            if attempt==5 or not any(k in str(err).lower() for k in ('bad_alloc','out of memory','memory allocation','-1073741801','3221225495')):raise
            time.sleep(12)
        else:break
    require(record==want[n],n)
    done[n]=sha(target)
    rebuilt.add(n)
    tmp=ledger.with_suffix('.tmp')
    tmp.write_text(json.dumps(done,indent=2))
    tmp.replace(ledger)
    if len(done)%10==0 or len(done)==len(mods):print('audited',len(done),n,flush=True)
require(done.keys()==mods.keys(),'unfinished')
while memory()<3000:time.sleep(4)
run414([sys.executable,'-B','-u',base/'replay_targets.py','--lean',lean,'--mathlib',mathlib,
        '--olean',obj],replay=True,check=True,cwd=base)
