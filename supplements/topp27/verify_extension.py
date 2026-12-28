"""Check the downstream proofs and replay their kernel declarations in a fresh process."""
import argparse, hashlib, json, os, re, subprocess, sys, shutil
from graphlib import TopologicalSorter
from pathlib import Path
from tools.serial import run414
cfg=argparse.ArgumentParser(description=__doc__)
root=Path(__file__).resolve().parent
cfg.add_argument('--mathlib',type=Path,required=True)
cfg.add_argument('--lean',type=Path,required=True)
cfg.add_argument('--base',type=Path,default=root/'baseline')
cfg.add_argument('--base-objects',type=Path,default=root/'work/v414/olean')
cfg.add_argument('--out',type=Path,default=root/'work/topp414')
cfg.add_argument('--all',action='store_true',help='Additionally replay baseline and downstream together with Mathlib only in the initial environment')
args=cfg.parse_args()
base=args.base.resolve()
lib=args.mathlib.resolve()
lean=args.lean.resolve()
original=args.base_objects.resolve()
out=args.out.resolve()
sys.path[:0]=[str(base/'formal'),str(base)]
import audit,replay_targets
replay_targets.verify_manifest()
def check(v,msg):
 if not v:raise ValueError(msg)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
check(subprocess.check_output([lean,'--short-version'],text=True).strip()=='4.14.0','toolchain')
mods=audit.discover()
graph,_=audit.plan(mods,False)
check(len(mods)==519 and all((original/(n+'.olean')).is_file() for n in mods),'missing base')
libs=audit.mathlib_paths(lib)
src=out/'src'
obj=out/'olean'
src.mkdir(exist_ok=False,parents=True)
obj.mkdir()
log=out/'evidence'
log.mkdir()
env=dict(os.environ)
env.pop('LEAN_SRC_PATH',None)
env["PATH"]=str(lean.parent)+os.pathsep+env['PATH']
env['LEAN_SYSROOT']=subprocess.check_output([lean,'--print-prefix'],text=True).strip()
env['LEAN_PATH']=os.pathsep.join(map(str,[obj,original,*libs]))
source=sorted((root/'core/formal').glob('Topp*.lean'))+sorted(f for f in (root/'lean').glob('*.lean') if f.name not in ('Quick.lean','CheckTOPP27.lean'))
local={p.stem:p for p in source}
check(not (local.keys()&mods.keys()),'shadowing baseline')
check((base/'CheckScope.lean').read_bytes()==local['CheckScope'].read_bytes(),'scope check drift')
deps={}
for n,p in local.items():
 body=p.read_text('utf8')
 imports=re.findall(r'(?m)^import ([.a-zA-Z0-9_]+)',body)
 check(all(d in mods or d in local or d.startswith('Mathlib.') for d in imports),n)
 deps[n]={d for d in imports if d in local}
 shutil.copyfile(p,src/p.name)
ordered=list(TopologicalSorter({n:sorted(d) for n,d in sorted(deps.items())}).static_order())
def run(name,argv,ctx,reserve=2400):
 p=run414([lean,'-j1','-DwarningAsError=true',*argv],cwd=src,env=ctx,replay=reserve>2500,
          stderr=subprocess.STDOUT,stdout=subprocess.PIPE)
 text=p.stdout.decode('utf8','replace').replace('\r\n','\n')
 (log/(name+'.txt')).write_bytes(text.encode())
 check(not p.returncode and 'sorryAx' not in text and 'native_decide' not in text,text[-2500:])
 return text
for n in ordered:
 run(n,['-o',obj/(n+'.olean'),n+'.lean'],env)
 print(n,flush=True)
(log/'hashes.json').write_text(json.dumps({n:dict(source=digest(local[n]),object=digest(obj/(n+'.olean'))) for n in ordered},indent=2))
shutil.copyfile(base/'KernelReplay.lean',src/'KernelReplay.lean')
def replay(names,suffix,bases):
 (log/(suffix+'-modules.txt')).write_bytes(''.join(n+'\n' for n in names).encode())
 ctx=dict(env,LEAN_PATH=os.pathsep.join(map(str,[*bases,*libs])))
 ctx['POLYHEX_REPLAY_LOG']=str(log/(suffix+'-trace.txt'))
 text=run(suffix,['--run','KernelReplay.lean',obj,log/(suffix+'-modules.txt')],ctx,8192)
 print(text,flush=True)
 check('Kernel replay passed' in text and 'Axioms ' in text,'replay incomplete')
replay(ordered,'extension',[original])
if args.all:
 for n in mods:shutil.copyfile(original/(n+'.olean'),obj/(n+'.olean'))
 b=list(TopologicalSorter({k:sorted(v) for k,v in sorted(graph.items())}).static_order())
 replay(b+ordered,'combined',[])
shutil.copyfile(root/'lean/CheckTOPP27.lean',src/'CheckTOPP27.lean')
text=run('CheckTOPP27',['CheckTOPP27.lean'],env)
for name in ('boundary_parity_of_simply_connected','cycles_iff_even_of_simply_connected','topp27',
             'topp27_sufficiency','topp27_simultaneous','all_boundary_cycles_even','topp27_explicit_geometry'):
 check(re.search(r"[.]"+name+r"' depends on axioms: \[propext,\s+Classical[.]choice,\s+Quot[.]sound\]",text),name)
check(re.search(r"[.]alternates_of_simply_connected' depends on axioms: \[propext,\s+Classical[.]choice,\s+Quot[.]sound\]",(log/'TOPP27.txt').read_text('utf8')),'alternates_of_simply_connected')
print('PASS',flush=True)
