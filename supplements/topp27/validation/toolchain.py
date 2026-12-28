"""Optional provenance check of a local Lean/Mathlib installation against a local source archive."""
import argparse, zipfile, hashlib, os, json, subprocess, sys
from pathlib import Path
def hashfile(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
    pins={'4.14.0':'4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84','4.35.0':'56a005855ea17e0b0958f73ec801ae140b0a1679'}
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ['lean','mathlib','archive','out']:
        parser.add_argument('--'+arg,type=Path,required=True)
    a=parser.parse_args()
    version=subprocess.check_output([a.lean,'--short-version'],text=True).strip()
    if version not in pins:raise ValueError(version)
    v=subprocess.check_output([a.lean,'--version'],text=True).strip()
    t=(a.mathlib/'lean-toolchain').read_text('utf-8-sig').strip()
    if t.split(':')[-1]!='v'+version:raise ValueError(t)
    names=set()
    with zipfile.ZipFile(a.archive) as z:
        if z.comment.decode()!=pins[version]:raise ValueError('unexpected archive revision')
        root='mathlib4-'+version+'/'
        diff=[]
        for info in z.infolist():
            k=info.filename.removeprefix(root)
            if not (k.startswith('Mathlib/') and k.endswith('.lean')) and k not in ['lean-toolchain','lake-manifest.json','Mathlib.lean']:continue
            if k in names or '..' in k.split('/') or k.startswith('/'):raise ValueError('ambiguous archive entry')
            names.add(k)
            f=a.mathlib/k
            if not f.is_file() or f.read_bytes()!=z.read(info):
                diff.append(k)
        if len(names)<5000 or diff:raise ValueError(('archive mismatch',len(names),diff[:10]))
    report=dict(lean=v,binary_sha256=hashfile(a.lean),mathlib_archive_commit=pins[version],
        mathlib_archive_sha256=hashfile(a.archive),lake_manifest_sha256=hashfile(a.mathlib/'lake-manifest.json'),
        checked_entries=len(names),scope='Mathlib.lean, Mathlib/**/*.lean, lean-toolchain and lake-manifest.json in the source archive. No external object rebuild.')
    a.out.parent.mkdir(exist_ok=True,parents=True)
    a.out.write_bytes((json.dumps(report,indent=2)+'\n').encode())
    print('PASS',v,pins[version],len(names))
if __name__=='__main__':main()
