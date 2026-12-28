"""Reproduce the complete Lean 4.14.0 build and independent replays, offline."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, sys
from audit_diff import run as diff, require, BASE, ROOT
from tools.serial import turn

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def replay_result(log, count):
    s=log.read_text('utf8')
    require('Kernel replay passed' in s and 'Project modules '+str(count) in s.splitlines(),log)
    require('Axioms [Classical.choice, Quot.sound, propext]' in s.splitlines(),log)
    require('sorryAx' not in s,log)

def check_objects(work):
    ledger=json.loads((work/'ledger.json').read_bytes())
    require(len(ledger)==519 and set(ledger)=={p.stem for p in (BASE/'formal').glob('*.lean')},'incomplete baseline')
    for n,h in ledger.items():
        require(digest(work/'olean'/(n+'.olean'))==h,n)
        require(digest(work/'src'/(n+'.lean'))==digest(BASE/'formal'/(n+'.lean')),n)
    return ledger

def finish(work, out, baseline_log, trace):
    ledger=check_objects(work)
    require('Matched kernel-replay.txt' in baseline_log.read_text('utf-8-sig'), 'baseline replay')
    require(len(trace.read_text('utf8').splitlines())==519, 'base trace')
    log=out/'evidence'
    for name,count in [('extension',23),('combined',542)]:
        replay_result(log/(name+'.txt'),count)
        listing=(log/(name+'-modules.txt')).read_text('utf8').splitlines()
        actual=[s.split()[0] for s in (log/(name+'-trace.txt')).read_text('utf8').splitlines()]
        require(listing==actual and len(set(listing))==count,'trace mismatch '+name)
    report=diff()
    downstream=json.loads((log/'hashes.json').read_bytes())
    for name in (log/'combined-modules.txt').read_text('utf8').splitlines():
        h=ledger[name] if name in ledger else downstream[name]['object']
        require(digest(out/'olean'/(name+'.olean'))==h,name)
    for name,h in report['downstream_sha256'].items():
        require(h==digest(out/'src'/Path(name).name),name)
    require(digest(out/'src'/'KernelReplay.lean')==digest(BASE/'KernelReplay.lean'),'replay code')
    shutil.copyfile(work/'ledger.json',log/'baseline-objects.json')
    shutil.copyfile(BASE/'kernel-replay.txt',log/'baseline-replay.txt')
    shutil.copyfile(trace,log/'baseline-trace.txt')
    (log/'source-diff.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
    (log/'PASS.txt').write_bytes(b'Lean 4.14.0\nOriginal modules rebuilt and verified against the audit report: 519\nOriginal kernel replay matched.\nNew proof modules: 22\nScope module identical to baseline: 1\nExternal signature and axiom checks passed.\nReplayed downstream modules: 23\nReplayed all modules together: 542\nTransitive axiom allowlist: propext Classical.choice Quot.sound\n')
    print('PASS. Rebuilt the original library, checked the signatures and replayed all 542 modules.')

def main():
    cfg=argparse.ArgumentParser(description=__doc__)
    cfg.add_argument('--lean',required=True,type=Path)
    cfg.add_argument('--mathlib',required=True,type=Path)
    cfg.add_argument('--work',default=ROOT/'work'/'clean414',type=Path)
    cfg.add_argument('--repo',type=Path)
    cfg.add_argument('--resume',action='store_true',help='Use only an interrupted local build in a trusted directory.')
    cfg.add_argument('--checkpoint',type=Path,help='With --resume, use a separate local rebuild.py checkpoint.')
    a=cfg.parse_args()
    require(not a.checkpoint or a.resume,'--checkpoint requires --resume')
    work=a.work.resolve()
    work.mkdir(parents=True,exist_ok=a.resume)
    report=diff(a.repo)
    (work/'source-diff.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
    common=['--lean',str(a.lean.resolve()),'--mathlib',str(a.mathlib.resolve())]
    def call(label,cmd,env):
        with (work/(label+'.txt')).open('wb') as f:
            p=subprocess.Popen([sys.executable,'-B','-u',*cmd],env=env,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            for line in p.stdout:
                f.write(line);f.flush()
                print(line.decode('utf8','replace').rstrip(),flush=True)
            require(p.wait()==0,label)
    v=a.checkpoint.resolve() if a.checkpoint else work/'base'
    t=work/'baseline-trace.txt'
    t.write_bytes(b'')
    env=dict(os.environ,POLYHEX_REPLAY_LOG=str(t),PYTHONUTF8='1')
    call('baseline',['rebuild.py',*common,'--out',v]+(['--resume'] if a.resume else []),env)
    check_objects(v)
    out=work/'proof'
    if out.exists():
        i=1
        while (work/f'proof-{i}').exists():i+=1
        out=work/f'proof-{i}'
    call('extension',['verify_extension.py',*common,'--base-objects',v/'olean','--out',out,'--all'],env)
    call('raw',['validation/check_raw.py',*common,'--objects',out/'olean','--out',out/'evidence/raw'],env)
    finish(v,out,work/'baseline.txt',t)
    print('The evidence is in',out/'evidence')

if __name__=='__main__': main()
