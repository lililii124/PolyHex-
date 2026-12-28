"""Apply the checked theorem at a type stated entirely with Lean and Mathlib."""
import argparse,sys,os,hashlib,subprocess,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT),str(ROOT/'baseline/formal')]
import audit
from tools.serial import turn,run414

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ('lean','mathlib','objects','out'):
        ap.add_argument('--'+arg,type=Path,required=True)
    ap.add_argument('--groups',type=Path)
    a=ap.parse_args()
    lean=a.lean.resolve()
    obj=a.objects.resolve()
    lib=a.mathlib.resolve()
    out=a.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    src=ROOT/'validation/RawSignature.lean'
    original=src.read_text('utf8')
    statement=audit.strip_comments(original).split('example',1)[1].split(' := by\n')[0]
    if 'PolyHex' in statement or 'sorry' in audit.strip_comments(original):raise ValueError('invalid application')
    if a.groups:
        modules=json.loads(a.groups.read_bytes())
        name,=[g for g,ns in modules.items() if 'TOPP27Geometry' in ns]
        paths=[lib/'.lake/build/lib/lean',*sorted(lib.glob('.lake/packages/*/.lake/build/lib/lean'))]
        version='4.35.0'
    else:
        name='TOPP27Geometry'
        paths=audit.mathlib_paths(lib)
        version='4.14.0'
    body=original.replace('import TOPP27Geometry\n','import '+name+'\n',1)
    scopes=ROOT/'validation/ScopeExamples.lean'
    scope_text=scopes.read_text('utf8')
    body='import Mathlib.Analysis.Convex.Contractible\n'+body
    body+='\n'+scope_text.removeprefix('import TOPP27Geometry\nimport Mathlib.Analysis.Convex.Contractible\n')
    if a.groups:
        api=(ROOT/'validation/Check435API.lean').read_text('utf8')
        body+='\n'+'\n'.join(line for line in api.splitlines() if not line.startswith('import '))+'\n'
    body+='\n#print axioms PolyHex.Prescribed.Unnumbered.topp27_explicit_geometry\n'
    source=out/src.name
    source.write_bytes(body.encode())
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,*paths])))
    env.pop('LEAN_SRC_PATH',None)
    env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
    if subprocess.check_output([lean,'--short-version'],text=True).strip()!=version:raise ValueError(version)
    cmd=[lean,'-j1','-DwarningAsError=true',source.name]
    opts=dict(env=env,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if a.groups:
        with turn(8192):
            p=subprocess.run(cmd,**opts)
    else:
        p=run414(cmd,**opts)
    (out/'raw.log').write_bytes(p.stdout.replace(b'\r\n',b'\n'))
    if p.returncode or b'sorryAx' in p.stdout:
        print(p.stdout.decode('utf8','replace')[:2000])
        raise ValueError('raw signature check')
    report={'Lean':version,'example_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
            'scope_sha256':hashlib.sha256(scopes.read_bytes()).hexdigest(),
            'compiled_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'import_sha256':hashlib.sha256((obj/(name+'.olean')).read_bytes()).hexdigest(),
            'output':p.stdout.decode('utf8').strip().replace('\r\n','\n'),'status':'PASS'}
    (out/'raw.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
    print('PASS. Lean',version,'accepted the fully expanded geometry application.')
if __name__=='__main__':main()
