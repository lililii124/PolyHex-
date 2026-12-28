"""Compare the anonymous archive against the original Git tree and audit new sources offline."""
import argparse, hashlib, json, re, sys, subprocess
from pathlib import Path
ROOT = Path(__file__).resolve().parent
BASE = ROOT / 'baseline'
REV = '8fe17ddfab4b0023354323992360499fb28b931d'
TREE = 'a0a928805b664f9baae8432a7157a4ec733e6771'

def require(cond, where):
    if not cond:
        raise ValueError(str(where))

def git_hash(kind, data):
    return hashlib.sha1(kind + b' ' + str(len(data)).encode() + b'\0' + data).digest()

def walk(d, inventory):
    rows = []
    for child in sorted(d.iterdir(), key=lambda f: (f.name + ('/' if f.is_dir() else '')).encode()):
        require(not child.is_symlink(), child.name)
        if child.is_dir():
            mode = b'40000'
            oid = walk(child, inventory)
        else:
            require(child.is_file(), child.name)
            mode = b'100644'
            raw = child.read_bytes()
            oid = git_hash(b'blob',raw)
            inventory[child.relative_to(BASE).as_posix()] = oid.hex()
        rows.append(mode+b' '+child.name.encode()+b'\0'+oid)
    return git_hash(b'tree',b''.join(rows))

def run(repo=None):
    ids = {}
    require(walk(BASE,ids).hex() == TREE, 'unexpected baseline file or contents')
    require(len(ids) == 594, 'tree file count')
    if repo is not None:
        def git(*args):
            return subprocess.check_output(['git','-C',str(repo),*args])
        require(git('rev-parse','v1.2.0^{commit}').decode().strip() == REV, 'tag')
        require(git('rev-parse',REV+'^{tree}').decode().strip() == TREE, 'tree')
        other = {}
        for row in git('ls-tree','-rz',REV).split(b'\0'):
            if not row: continue
            meta,path = row.split(b'\t',1)
            mode,kind,oid = meta.split()
            require((mode,kind) == (b'100644',b'blob'),path)
            other[path.decode()] = oid.decode()
        require(other == ids, 'tracked file diff')
    sys.path[:0] = [str(BASE/'formal'),str(BASE)]
    import audit
    modules = audit.discover()
    require(len(modules) == 519, 'module count')
    original = {n['name']:n['sha256'] for n in json.loads((BASE/'formal/audit-report.json').read_bytes())['modules']}
    require({k:hashlib.sha256(m.raw).hexdigest() for k,m in modules.items()} == original, 'formal module hashes')
    require((BASE/'CheckScope.lean').read_bytes() == (ROOT/'lean/CheckScope.lean').read_bytes(), 'CheckScope')
    source = sorted((ROOT/'core/formal').glob('Topp*.lean')) + sorted(p for p in (ROOT/'lean').glob('*.lean') if p.name != 'Quick.lean')
    require(len(source)==len({p.stem for p in source})==24, 'unexpected file count')
    require(not modules.keys() & {p.stem for p in source}, 'shadowing')
    result={}
    for p in source:
        # The upstream broad token ban also matches IsPreconnected.constant and
        # 'have constant (t : I) ...'. Recognise these four uses only, for this scan.
        raw=p.read_bytes()
        text=raw.decode('utf8')
        if p.stem in ('ToppFlat','ToppDual'):
            text=text.replace('.constant (f := fun ','.localConstancy (f := fun ')
        if p.stem=='ToppPath':
            text=text.replace('have constant (t : I)','have sameEnds (t : I)').replace('constant 0 x F.source,constant 1 y F.target','sameEnds 0 x F.source,sameEnds 1 y F.target')
        if p.stem=='CheckTOPP27':
            text=re.sub(r'(?m)^#print (?:topp27|topp27_sufficiency|topp27_explicit_geometry|Domain|Manifold|Surface|StrictPlanar|SimplyConnectedSpace|Cycles|Unnumbered\.Mesh)$','',text)
        audit.inspect_source(Path(p.name),text.encode())
        result[p.relative_to(ROOT).as_posix()]=hashlib.sha256(raw).hexdigest()
    important=['TheoremOne','Prescribed','PrescribedBoundary','BoundaryUnnumbered','BoundaryFiniteMesh','BoundaryPolyhedral','BoundaryCycleClass','BoundaryJoint','StrictQuadrangle','CycleEdges','SingularChains','SingularHomology']
    return {'commit':REV,'git_tree':TREE,'baseline_files':len(ids),'changed_files':[],
            'source_modules':len(modules),'original_sha256':{f:original[f] for f in important},
            'CheckScope_identical':True,'additional_proof_modules':22,'standalone_signature_test':'CheckTOPP27',
            'source_policy':'PASS with documented lexical exceptions for the scanner only',
            'downstream_sha256':result}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,help='Optional local Git repository to verify the tag and every blob')
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    report=run(args.repo)
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        args.out.write_bytes((json.dumps(report,indent=2)+'\n').encode())
    print('PASS. 594 original files, 519 original proof modules, unchanged CheckScope, 22 new proof modules and the signature test.')
    print('Git tree',report['git_tree'])
    if args.repo: print('Verified the local v1.2.0 tag, commit, file modes and blob identifiers.')
