"""Validate the evidence and materialize the pinned base from a local Git clone."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile, zipfile
from audit_diff import BASE, REV, ROOT, TREE, require, run

def git(repo,*args):
    return subprocess.check_output(['git','-C',str(repo),*args])

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def check():
    table={}
    for line in (ROOT/'SHA256SUMS').read_text('utf-8').splitlines():
        h,name=line.split('  ',1)
        file=ROOT/name
        require(name not in table and file.resolve().is_relative_to(ROOT) and not file.is_symlink(),name)
        require(sha(file)==h,name)
        table[name]=h
    report=json.loads((ROOT/'evidence/source-diff.json').read_bytes())
    require(report['commit']==REV and report['git_tree']==TREE and report['changed_files']==[],'base')
    req=report['downstream_sha256']
    require(len(req)==24 and all(table[n]==h for n,h in req.items()),'proof hashes')
    data=ROOT/'evidence'
    obj=json.loads((data/'combined/objects.json').read_bytes())
    ext=json.loads((data/'extension/hashes.json').read_bytes())
    for file,h in req.items():
        key=Path(file).stem
        if key=='CheckTOPP27': continue
        require(ext[key]=={'source':h,'object':obj[key]},key)
    for kind,hashes,n in [('combined',obj,542),('extension',ext,23)]:
        root=data/kind
        modules=(root/(kind+'-modules.txt')).read_text('utf8').splitlines()
        trace=(root/(kind+'-trace.txt')).read_text('utf8').splitlines()
        require(len(modules)==len(hashes)==n and set(modules)==set(hashes),kind)
        require(modules==[line.split()[0] for line in trace],kind+' trace')
        lines=(root/(kind+'.txt')).read_text('utf8').splitlines()
        require('Kernel replay passed' in lines and 'Project modules '+str(n) in lines,kind+' replay')
        require('Axioms [Classical.choice, Quot.sound, propext]' in lines,kind+' axioms')
    raw=json.loads((data/'raw414/raw.json').read_bytes())
    require(raw['status']=='PASS' and raw['import_sha256']==obj['TOPP27Geometry'],'application')
    for key,name in [('example','validation/RawSignature.lean'),('scope','validation/ScopeExamples.lean'),
                     ('compiled','evidence/raw414/RawSignature.lean')]:
        require(raw[key+'_sha256']==table[name],name)
    print('Matched',len(table),'files, the recorded proof hashes and both replay traces.')
    print('File consistency only. Run the versioned checks in README.md for fresh Lean runs.')
    return report

def prepare(repo,expected):
    require(git(repo,'rev-parse','v1.2.0^{commit}').decode().strip()==REV,'tag')
    require(git(repo,'rev-parse',REV+'^{tree}').decode().strip()==TREE,'tree')
    if not BASE.exists():
        with tempfile.TemporaryDirectory(dir=ROOT,prefix='source-') as temp:
            arc=Path(temp)/'source.zip'
            dest=Path(temp)/'tree'
            dest.mkdir()
            git(repo,'archive','--format=zip','-o',str(arc),REV)
            with zipfile.ZipFile(arc) as z:
                for item in z.infolist():
                    path=dest/item.filename
                    require(path.resolve().is_relative_to(dest.resolve()),item.filename)
                    if item.is_dir(): continue
                    path.parent.mkdir(exist_ok=True,parents=True)
                    with z.open(item) as src,path.open('xb') as dst:
                        shutil.copyfileobj(src,dst)
            dest.rename(BASE)
    require(run(repo)==expected,'source report')
    print('Pinned Git tree verified. 594 original files and 24 downstream inputs.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,help='Local PolyHex repository containing v1.2.0')
    a=p.parse_args()
    report=check()
    if a.repo: prepare(a.repo.resolve(),report)
