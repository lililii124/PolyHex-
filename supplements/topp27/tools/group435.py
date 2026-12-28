"""Build ordinary Lean files in dependency order. No prebuilt PolyHex modules are needed."""
from prepare435 import *
from hashlib import sha256
import argparse
import modules435 as mod
args=argparse.ArgumentParser()
args.add_argument('--out',type=Path,default=root/'work'/'units435')
args.add_argument('--stage',action='store_true')
args.add_argument('--modules',action='store_true',help='Use public imports, exposed definitions and per-module setup.')
args.add_argument('--stop',type=int)
args.add_argument('--keep-going',action='store_true')
args.add_argument('--reuse-individual',action='store_true',help='Development only. Use the initial 30 .olean files from port435.')
a=args.parse_args()
folder=a.out.resolve()
gsrc=folder/'src'
gobj=folder/'olean'
glog=folder/'logs'
for p in gsrc,gobj,glog: p.mkdir(exist_ok=True,parents=True)
for n in files:
 if not (src/(n+'.lean')).is_file():raise ValueError(n)
order=list(TopologicalSorter({n:sorted(d) for n,d in sorted(graph.items())}).static_order())
seed=(tools/'seeds435.txt').read_text().split()
if a.modules and a.reuse_individual:raise ValueError('incompatible module format')
plan=tools/('compact435.json' if a.modules else 'groups435.json')
if a.modules and not plan.exists():raise ValueError('missing public module plan')
if not plan.exists():
 groups={n:[n] for n in seed}
 chunk=[]
 count=0
 idx=0
 def emit():
  global chunk,count,idx
  if chunk:
   idx+=1
   groups['PolyHexPart%03d'%idx]=chunk
   chunk=[]
   count=0
 for n in order:
  if n in seed:continue
  length=files[n].stat().st_size
  if count+length>92000 or n in ['TOPP27','TOPP27Geometry','CheckTOPP27','CheckScope']:emit()
  chunk.append(n);count+=length
  if n in ['CheckScope','TOPP27','TOPP27Geometry','CheckTOPP27']:emit()
 emit()
 plan.write_bytes((json.dumps(groups,indent=2)+'\n').encode())
groups=json.loads(plan.read_text())
exports=json.loads((tools/'public435.json').read_text()) if a.modules else {}
owner={n:g for g,ns in groups.items() for n in ns}
if set(owner)!=set(files) or len(owner)!=sum(map(len,groups.values())):raise ValueError('missing or overlapping source files')
offsets={}
parents={}
seen=set()
for g,ns in groups.items():
 includes=[]
 body=[]
 ranges=[]
 for n in ns:
  orig=(src/(n+'.lean')).read_text('utf8')
  if n in exports:orig=mod.expose(orig,exports[n])
  for dep in re.findall(r'(?m)^import (\S+)',orig):
   if dep in owner:
    if dep not in seen:raise ValueError((n,dep))
    if owner[dep]==g:continue
    dep=owner[dep]
   if dep not in includes:includes.append(dep)
  seen.add(n)
  if g==n:continue
  body.extend(['','/- '+n+'.lean -/','section Unit'+n])
  b=len(body)
  body.extend(re.sub(r'(?m)^import \S+[\t ]*$','',orig).splitlines())
  ranges.append((n,b+1,len(body)))
  body.append('end Unit'+n)
 if a.modules:
  if ns==[g]:raise ValueError('individual entry in grouped module plan')
  prefix=['module',*('public import '+d for d in includes),'@[expose] public section']
  data=('\n'.join(prefix+body)+'\n').encode()
  offsets[g]=[(n,i+len(prefix),j+len(prefix)) for n,i,j in ranges]
 elif ns==[g]:
  data=(src/(g+'.lean')).read_bytes()
  offsets[g]=[(g,1,len(data.splitlines()))]
 else:
  data=('\n'.join(['import '+d for d in includes]+body)+'\n').encode()
  offsets[g]=[(n,i+len(includes),j+len(includes)) for n,i,j in ranges]
 parents[g]=[d for d in includes if d in groups]
 path=gsrc/(g+'.lean')
 if not path.exists() or path.read_bytes()!=data:path.write_bytes(data)
(folder/'lines.json').write_bytes(json.dumps(offsets,indent=2).encode())
(folder/'modules.txt').write_bytes(('\n'.join(groups)+'\n').encode())
print('Staged',len(files),'files in',len(groups),'compilation units.',flush=True)
if a.stage:sys.exit(0)
def digest(p):return sha256(p.read_bytes()).hexdigest()
if subprocess.check_output([lean,'--short-version'],env=env,text=True).strip()!='4.35.0':
 raise ValueError('expected Lean 4.35.0')
if (lib/'lean-toolchain').read_text('utf-8-sig').strip().split(':')[-1]!='v4.35.0':
 raise ValueError('expected Mathlib v4.35.0 toolchain')

def save(p,b):
 q=p.with_suffix('.part')
 q.write_bytes(b)
 q.replace(p)
ledger=folder/'ledger.json'
records=json.loads(ledger.read_bytes()) if ledger.is_file() else {}
env['LEAN_PATH']=os.pathsep.join([str(gobj),*env['LEAN_PATH'].split(os.pathsep)[1:]])
env['LEAN_SYSROOT']=str(lean.parents[1])
if a.modules: arts=mod.setup(lean,env)
ok={}
fail=[]
reused=[]
for g,ns in groups.items():
 if a.stop and g.startswith('PolyHexPart') and int(g[11:])>a.stop:break
 if not all(d in ok for d in parents[g]):continue
 current=gsrc/(g+'.lean')
 dest=gobj/(g+'.olean')
 log=glog/(g+'.txt')
 record=dict(source=digest(current),imports={d:ok[d] for d in parents[g]})
 entry=records.get(g,{})
 if a.reuse_individual and g in seed:
  require=out/(g+'.olean')
  if not require.is_file() or require.stat().st_mtime<(src/(g+'.lean')).stat().st_mtime: raise ValueError('outdated seed '+g)
  if not dest.is_file() or digest(dest)!=digest(require):save(dest,require.read_bytes())
  ok[g]=digest(dest)
  reused.append(g);continue
 if dest.exists() and log.exists() and entry.get('object')==digest(dest) and entry.get('record')==record and entry.get('log')==digest(log) and (not a.modules or entry.get('parts') and entry['parts']==mod.parts(gobj,g)):
  ok[g]=digest(dest)
  continue
 print('Compiling',g,','.join(ns),flush=True)
 from contextlib import nullcontext
 with (nullcontext() if a.modules else turn(8192)):
  start=time.monotonic()
  if a.modules:
   with log.open('wb') as handle:
    p=mod.run(lean,env,gsrc,current,dest,handle,arts,ok)
    peak=0
  else:
   with log.open('wb') as handle:
    p=subprocess.Popen([lean,'-j1','-o',dest,current.name],cwd=gsrc,env=env,stdout=handle,stderr=subprocess.STDOUT)
   peak=0
   if os.name=='nt':
    try:
     import psutil
     child=psutil.Process(p.pid)
     while p.poll() is None:
      try:peak=max(peak,child.memory_info().peak_pagefile)
      except (psutil.Error,AttributeError):break
      time.sleep(.45)
    except ImportError:pass
   p.wait()
  perf=[g,p.returncode,round(time.monotonic()-start,2),round(peak/2**20)]
  with (folder/'cost.jsonl').open('a') as hist:hist.write(json.dumps(perf)+'\n')
  text=log.read_text('utf8',errors='replace')
 if p.returncode or 'sorryAx' in text or re.search(r'uses .sorry.|(^|\s)error[:(]',text,re.M):
  dest.unlink(missing_ok=True)
  fail.append(g)
  print('FAIL',perf,flush=True)
  if not a.keep_going:break
  continue
 ok[g]=digest(dest)
 records[g]=dict(record=record,object=ok[g],log=digest(log))
 if a.modules:
  records[g]['parts']=mod.parts(gobj,g)
  if not records[g]['parts']:raise ValueError('missing module parts '+g)
 save(ledger,json.dumps(records,indent=2).encode())
 print('PASS',perf,flush=True)
print(len(ok),'units checked,',len(reused),'in development mode,',sum(len(groups[g]) for g in ok),'sources. Failed:',fail)
sys.exit(1 if fail else 0)
