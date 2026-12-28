"""Check that all protected declarations retain their original source across the port.
A term and library audit is still required. This is a source comparison, not a kernel proof."""
import hashlib, json, re, sys, difflib, argparse
from pathlib import Path
from audit_diff import ROOT, BASE, require
sys.path.insert(0,str(BASE/'formal'))
import audit
PROTECTED={
 'TheoremOne':'Tet halfQuad Compatible HasMesh Sufficient RationalClaim LinearClaim TheoremOne',
 'Prescribed':'HalfSpace Manifold Quad Quad.body Grid Domain ProperFace Facet Output RationalPoint Grid.Rational Output.Rational NullBoundary Conditions',
 'BoundaryFiniteMesh':'Edge Cycles RationalSurface Mesh RationalMesh',
 'BoundaryFiniteTets':'half Triangulation',
 'BoundaryPolyhedral':'Tuple Polyhedral Surface Lists',
 'BoundaryQuadContact':'body side Contact',
 'BoundaryUnnumbered':'Statement',
 'CycleEdges':'degree EvenDegrees Orders Directed Bounds edgePair unorderedEdges CycleConditions',
 'StrictQuadrangle':'StrictPlanar','CubeFacesIff':'FacePoset','CubeExample':'cube',
 'Assembly':'Face','Cubical':'X Corner first second bit Adj HexCell Mesh',
 'EvenBoundary':'Alternates'}
def protected(s,n):
    text=audit.strip_comments(s)
    m=re.search(r'(?m)^(?:noncomputable )?(?:def|abbrev|structure|inductive) '+re.escape(n)+r'(?=\s|$).*',text)
    require(m is not None,'definition '+n)
    lines=text[m.start():].splitlines()
    b=[lines[0]]
    for row in lines[1:]:
        if row and not row[0].isspace():break
        b.append(row)
    return '\n'.join(r.rstrip() for r in b).strip()
def h(s):
    return hashlib.sha256(s.encode()).hexdigest()
def inventory(src, changes):
    files={f.stem:f for f in (BASE/'formal').glob('*.lean')}
    files.update({f.stem:f for f in (ROOT/'lean').glob('*.lean') if f.stem!='Quick'})
    files.update({f.stem:f for f in (ROOT/'core/formal').glob('Topp*.lean')})
    require(len(files)==543,'expected 543 source files')
    out={};same=0;edits=[];selected={}
    for key,f in sorted(files.items()):
        old=f.read_text('utf8')
        new=(src/f.name).read_text('utf8')
        if old==new:same+=1
        else:
            edits.extend(difflib.unified_diff(old.splitlines(True),new.splitlines(True),'original/'+f.name,'lean435/'+f.name))
            out[key]={'original':h(old),'ported':h(new)}
        if key in PROTECTED:
            for name in PROTECTED[key].split():
                a=protected(old,name)
                b=protected(new,name)
                require(a==b,key+' '+name)
                selected[key+'.'+name]=h(a)
        if key in {'TOPP27','TOPP27Geometry','CheckTOPP27','CheckScope'}:
            require(old==new,key)
        code=audit.strip_comments(new)
        for m in re.finditer(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|trustCompiler|unsafe|implemented_by|partial|extern|run_tac|run_cmd|elab|elab_rules|macro_rules|mkSorry|opaque|addDecl|addAndCompile)\b|(?m:^[ \t]*constant\s+(?![01] )(?=\S))',code):
            raise ValueError(f'{key}: prohibited token {m[0]}')
        def declarations(s):
            return re.findall(r'(?m)^(?:@\[[^]]+\]\s+)?(?:(?:noncomputable|private|protected)\s+)*(?:theorem|lemma|structure|def|abbrev|inductive)\s+([\w.?!\']+)',audit.strip_comments(s))
        from collections import Counter
        missing=Counter(declarations(old))-Counter(declarations(new))
        require(not missing,(f.name,missing))
    changes.write_bytes(''.join(edits).encode())
    return {'files':len(files),'unchanged_after_LF':same,'changed':out,'protected_declarations':selected,
            'unchanged_entry_files':['TOPP27','TOPP27Geometry','CheckTOPP27','CheckScope'],
            'full_diff_sha256':hashlib.sha256(changes.read_bytes()).hexdigest()}
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--src',type=Path,default=ROOT/'work/port435/src')
    ap.add_argument('--out',type=Path,default=ROOT/'work/port435/diff')
    a=ap.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    report=inventory(a.src,a.out/'port.diff')
    (a.out/'changes.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
    print('Inspected',report['files'],'sources. Unchanged protected definitions:',len(report['protected_declarations']),'Changed files:',len(report['changed']))
