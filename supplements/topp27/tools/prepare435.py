"""Stage and try the fixed source on 4.35 with import name changes recorded."""
import sys, os, subprocess, re, json, time
from serial import turn
from pathlib import Path
from graphlib import TopologicalSorter
root = Path(__file__).resolve().parents[1]
tools=root/'tools'
work=root/'work/port435'
out=work/'olean'
src=work/'src'
errors=work/'logs'
for p in (src,out,errors): p.mkdir(exist_ok=True, parents=True)
lib=Path(os.environ.get('POLYHEX_MATHLIB435',tools/'mathlib4-4.35.0')).resolve()
lean=Path(os.environ.get('POLYHEX_LEAN435',tools/'lean-4.35.0-windows/bin/lean.exe')).resolve()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,lib/'.lake/build/lib/lean',*sorted(lib.glob('.lake/packages/*/.lake/build/lib/lean'))])))
env.pop("LEAN_SRC_PATH",None)
env["PATH"]=str(lean.parent)+os.pathsep+env["PATH"]
changed={
'Mathlib.Analysis.Convex.Normed':'Mathlib.Analysis.Normed.Module.Convex',
'Mathlib.Analysis.NormedSpace.HahnBanach.Separation':'Mathlib.Analysis.LocallyConvex.Separation',
'Mathlib.LinearAlgebra.FiniteDimensional':'Mathlib.LinearAlgebra.FiniteDimensional.Basic',
'Mathlib.Topology.Homeomorph':'Mathlib.Topology.Homeomorph.Lemmas'}
files={f.stem:f for f in (root/'baseline/formal').glob('*.lean')}
files.update({f.stem:f for f in (root/'lean').glob('*.lean') if f.stem!='Quick'})
files.update({f.stem:f for f in (root/'core/formal').glob('Topp*.lean')})
graph={}
for n,f in files.items():
 body=f.read_text(encoding='utf8')
 deps=re.findall(r'(?m)^import ([A-Za-z0-9_.]+)',body)
 graph[n]={j for j in deps if j in files}
 for dep in deps:
  if dep in changed: body=body.replace('import '+dep+'\n','import '+changed[dep]+'\n')
 if n=='FaceDuality':
  body='import Mathlib.Algebra.Field.ZMod\n'+body
  body=body[:body.index('  obtain ⟨f, hf⟩')] + '''  obtain ⟨f,hf,eq⟩ := LinearMap.exists_extend_of_notMem (K := F2) (V := V) (V' := F2) (p := p) (v := v) 0 out 1
  exact ⟨f,eq,fun w hw => LinearMap.congr_fun hf ⟨w,hw⟩⟩

''' + body[body.index('theorem solve_system'):]
  body=body.replace('Pi.single_apply, ite_mul, mul_ite','Pi.single_apply, mul_ite')
 patch=tools/'port435'/f.name
 if patch.exists():body=patch.read_text('utf8')
 from migrate435 import update
 body=update(n,body)
 graph[n]={j for j in re.findall(r'(?m)^import ([A-Za-z0-9_.]+)',body) if j in files}
 dest=src/f.name
 if not dest.exists() or dest.read_bytes()!=body.encode():dest.write_bytes(body.encode())
