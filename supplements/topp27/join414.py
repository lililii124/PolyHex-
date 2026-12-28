"""Replay 519 original and 23 extension modules together. A diagnostic until the baseline ledger matches."""
from pathlib import Path
from graphlib import TopologicalSorter
import os, sys, argparse, shutil, json, subprocess
from check414 import ROOT, BASE, digest, require, diff, replay_result, turn
def main():
    cfg=argparse.ArgumentParser(description=__doc__)
    for arg in ['lean','mathlib','base-objects','extension','out']:
        cfg.add_argument('--'+arg,type=Path,required=True)
    a=cfg.parse_args()
    source=diff()
    import audit
    stage=a.out.resolve()
    obj=stage/'olean'
    logs=stage/'evidence'
    extension=a.extension.resolve()
    orig=a.base_objects.resolve()
    work=stage/'src'
    logs.mkdir(parents=True)
    obj.mkdir()
    work.mkdir()
    base=audit.discover()
    graph,_=audit.plan(base,False)
    names=list(TopologicalSorter({k:sorted(v) for k,v in sorted(graph.items())}).static_order())
    added=(extension/'evidence/extension-modules.txt').read_text('utf8').splitlines()
    extra=json.loads((extension/'evidence/hashes.json').read_bytes())
    require(len(added)==23 and not set(names)&set(added),'module inventory')
    for path,h in source['downstream_sha256'].items():
        require(digest(extension/'src'/Path(path).name)==h,path)
    for n in names+added:
        p=(orig if n in base else extension/'olean')/(n+'.olean')
        if n in extra:
            require(extra[n]['object']==digest(p),n)
        shutil.copyfile(p,obj/p.name)
    shutil.copyfile(BASE/'KernelReplay.lean',work/'KernelReplay.lean')
    listing=logs/'combined-modules.txt'
    listing.write_bytes(('\n'.join(names+added)+'\n').encode())
    before={n:digest(obj/(n+'.olean')) for n in names+added}
    (logs/'objects.json').write_bytes(json.dumps(before,indent=2).encode())
    lean=a.lean.resolve()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,audit.mathlib_paths(a.mathlib.resolve()))))
    env.pop('LEAN_SRC_PATH',None)
    env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
    env['POLYHEX_REPLAY_LOG']=str(logs/'combined-trace.txt')
    with turn(8192):
        env['LEAN_SYSROOT']=subprocess.check_output([lean,'--print-prefix'],text=True).strip()
        version=subprocess.check_output([lean,'--short-version'],text=True).strip()
        require(version=='4.14.0','Lean version')
        p=subprocess.run([lean,'-j1','-DwarningAsError=true','--run','KernelReplay.lean',obj,listing],
                         cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    transcript=logs/'combined.txt'
    transcript.write_bytes(p.stdout.replace(b'\r\n',b'\n'))
    print(transcript.read_text('utf8')[-1500:])
    require(p.returncode==0,'replay failed')
    replay_result(transcript,542)
    require(before=={n:digest(obj/(n+'.olean')) for n in names+added},'changed inputs')
    require([s.split()[0] for s in (logs/'combined-trace.txt').read_text().splitlines()]==names+added,'trace mismatch')
    print('Verified the combined replay. Establish source provenance separately.')
if __name__=='__main__':main()
