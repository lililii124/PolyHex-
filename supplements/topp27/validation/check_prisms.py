"""Check and replay the separate Mathlib-only tests of the input conventions."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from audit_diff import require
from tools.serial import run414, run435
from tools import modules435

SOURCE = ROOT/'validation/PrismObstruction.lean'
RUNNERS = {'4.14.0':ROOT/'baseline/KernelReplay.lean',
           '4.35.0':ROOT/'tools/replay435/KernelReplay435.lean'}
TARGETS = ('prism_simply_connected','concave_obstruction','marked_vertex','straight_obstruction')

def sha(p):
    return sha256(p.read_bytes()).hexdigest()

def body(version):
    value=SOURCE.read_text('utf8')
    return (modules435.client_body(value) if version=='4.35.0' else value).encode()

def summary(version, directory):
    lines = (directory/'replay.txt').read_text('utf8').splitlines()
    require('Project modules 1' in lines and 'Kernel replay passed' in lines and
            'Axioms [Classical.choice, Quot.sound, propext]' in lines, 'prism replay')
    require((directory/'modules.txt').read_text('utf8').splitlines()==[SOURCE.stem], 'module name')
    trace = (directory/'trace.txt').read_text('utf8').splitlines()
    require(len(trace)==1 and trace[0].split()[0]==SOURCE.stem,'prism trace')
    source = SOURCE.read_text('utf8')
    require(all(s.startswith('import Mathlib.') for s in source.splitlines() if s.startswith('import ')),
            'geometry library imported')
    compiler = (directory/'compile.txt').read_text('utf8')
    for name in TARGETS:
        pattern = (re.escape("'PolyHex.ScopeTests."+name+"' depends on axioms:")+
                   r"\s*\[propext,\s*Classical\.choice,\s*Quot\.sound\]")
        require(re.search(pattern,compiler),name)
    result=dict(version=version,source=sha(SOURCE),runner=sha(RUNNERS[version]),theorems=list(TARGETS),
                records={f:sha(directory/f) for f in ('compile.txt','modules.txt','trace.txt','replay.txt')})
    if version=='4.35.0':
        result['module_source']=sha256(body(version)).hexdigest()
        require('Modules with private parts 1' in lines,'private proof terms')
    return result

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ('lean','mathlib','out'):
        cli.add_argument('--'+k, type=Path, required=True)
    a=cli.parse_args()
    lean=a.lean.resolve()
    lib=a.mathlib.resolve()
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    log=out/'evidence'
    log.mkdir()
    version=subprocess.check_output([lean,'--short-version'],text=True).strip()
    require(version in RUNNERS and (lib/'lean-toolchain').read_text('utf-8-sig').strip().endswith(':v'+version),
            'Lean or Mathlib version')
    if version=='4.14.0':
        sys.path.insert(0,str(ROOT/'baseline/formal'))
        import audit
        paths=audit.mathlib_paths(lib)
    else:
        paths=[lib/'.lake/build/lib/lean',*sorted(lib.glob('.lake/packages/*/.lake/build/lib/lean'))]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),POLYHEX_REPLAY_LOG=str(log/'trace.txt'))
    env.pop('LEAN_SRC_PATH',None)
    env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
    env['LEAN_SYSROOT']=subprocess.check_output([lean,'--print-prefix'],text=True).strip()
    def run(name,*command):
        opts=dict(cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        args=[lean,'-j1',*command]
        if version=='4.14.0':
            result=run414(args,**opts,replay=name=='replay')
        elif name=='compile':
            result=modules435.client(lean,env,source,label='prism435-compile')
        else:
            result=run435(args,label='prism435-replay',cwd=out,env=env,full=True)
        text=result.stdout.decode('utf8','replace').replace('\r\n','\n')
        (log/(name+'.txt')).write_bytes(text.encode())
        print(text[:1800],flush=True)
        require(result.returncode==0 and 'sorryAx' not in text,name)
    source=out/SOURCE.name
    source.write_bytes(body(version))
    obj=source.with_suffix('.olean')
    run('compile','-DwarningAsError=true','-o',obj.name,source.name)
    listing=log/'modules.txt'
    listing.write_bytes((SOURCE.stem+'\n').encode())
    parts=[obj] if version=='4.14.0' else [obj,obj.with_suffix('.olean.server'),obj.with_suffix('.olean.private')]
    digest=[sha(p) for p in parts]
    run('replay','--run',RUNNERS[version],out,listing)
    require([sha(p) for p in parts]==digest and source.read_bytes()==body(version),'input changed')
    report=summary(version,log)
    report['object']=digest[0]
    if version=='4.35.0':
        report['extra_parts']=digest[1:]
    (log/'result.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
    print('PASS',version,'independent prism tests')

if __name__=='__main__':
    main()
