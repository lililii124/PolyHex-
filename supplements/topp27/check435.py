"""Recreate a clean port from the pinned 4.14 sources and check it on Lean 4.35."""
import argparse, os, sys, subprocess
from pathlib import Path
from audit_diff import run, ROOT, require
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--mathlib',required=True,type=Path)
    p.add_argument('--work',default=ROOT/'work/clean435',type=Path)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--modules',action='store_true',help='Use Lean public modules and standard module setup.')
    a=p.parse_args()
    lean=a.lean.resolve()
    lib=a.mathlib.resolve()
    out=a.work.resolve()
    out.mkdir(exist_ok=a.resume,parents=True)
    run()
    env=dict(os.environ,POLYHEX_LEAN435=str(lean),POLYHEX_MATHLIB435=str(lib),PYTHONUTF8='1')
    require(subprocess.check_output([lean,'--short-version'],text=True).strip()=='4.35.0','Lean version')
    require((lib/'lean-toolchain').read_text('utf-8-sig').strip().endswith(':v4.35.0'),'Mathlib toolchain')
    def execute(*cmd):
        subprocess.run([sys.executable,'-B','-u',*cmd],check=True,cwd=ROOT,env=env)
    execute('tools/compat_early.py')
    mode=['--modules'] if a.modules else []
    plan='tools/compact435.json' if a.modules else 'tools/groups435.json'
    execute('tools/group435.py','--out',out,'--stage',*mode)
    execute('inspect435.py','--out',out/'source-review')
    execute('validation/SignatureDiff.py','--out',out/'source-review/signatures.json')
    execute('tools/group435.py','--out',out,*mode)
    target=out/'replay'
    i=0
    while target.exists():
        i+=1;target=out/f'replay-{i}'
    execute('tools/replay435/replay.py','--lean',lean,'--mathlib',lib,
            '--groups',plan,'--modules-list',out/'modules.txt',
            '--src',out/'src','--olean',out/'olean','--out',target,'--require-topp27')
    require((target/'PASS.txt').is_file(),'replay receipt')
    execute('validation/check_raw.py','--lean',lean,'--mathlib',lib,'--objects',out/'olean',
            '--groups',plan,'--out',target/'raw')
    print('PASS. See',target)
if __name__=='__main__':main()
