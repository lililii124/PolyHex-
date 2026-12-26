"""Check the complete exported HEX8 mesh using integer arithmetic.

The sole geometric inputs are a prescribed OBJ boundary, the integer VTK
connectivity, and primitive homogeneous coordinates in a parallel gzip file.
This module does not call any triangulator, mesh generator or local template.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q
from math import gcd,lcm
from check_export import check_incidence,file_hash
import argparse, gzip, json, time
import numpy as np

HERE=Path(__file__).resolve().parent
DEFAULT_OBJ=HERE/'data'/'warped.obj'
DEFAULT_VTK=HERE/'data'/'mesh.vtk'
if not __debug__:
    raise SystemExit('Run Python without -O. The assertions are the verifier.')

def load_vtk(path):
    """Big-endian binary VTK 3.0. Ignore optional trailing data arrays."""
    with Path(path).open('rb') as f:
        assert f.readline().startswith(b'# vtk DataFile Version 3.')
        f.readline()
        assert f.readline().strip()==b'BINARY'
        assert f.readline().strip()==b'DATASET UNSTRUCTURED_GRID'
        points,count,kind=f.readline().split()
        assert points==b'POINTS' and kind==b'double'
        n=int(count)
        V=np.fromfile(f,dtype='>f8',count=3*n).reshape(n,3)
        assert f.readline()==b'\n'
        cells,count,total=f.readline().split()
        m=int(count)
        assert cells==b'CELLS' and int(total)==9*m
        a=np.fromfile(f,dtype='>i4',count=9*m).reshape(m,9)
        assert np.all(a[:,0]==8)
        assert f.readline()==b'\n'
        assert f.readline().split()==[b'CELL_TYPES',count]
        types=np.fromfile(f,dtype='>i4',count=m)
        assert len(types)==m and np.all(types==12)
        H=a[:,1:].astype(np.int32)
    assert H.min()==0 and H.max()==n-1 and len(np.unique(H))==n
    assert np.all(np.diff(np.sort(H,axis=1),axis=1)>0)
    return V,H

def integer_points(path):
    with gzip.open(path,'rb') as f:
        rows=[tuple(map(int,line.split())) for line in f]
    assert all(len(v)==4 and v[3]>0 and gcd(*v)==1 for v in rows)
    assert len(set(rows))==len(rows)
    return rows

def wedge(a,b):
    x,y,z,w=a
    p,q,r,s=b
    return x*q-y*p,x*r-z*p,x*s-w*p,y*r-z*q,y*s-w*q,z*s-w*r

def pairing(a,b):
    # det(A,B,C,D) from the exterior products A^B and C^D, xyzw order.
    x,y,z,u,v,w=a
    p,q,r,e,f,g=b
    return x*g-y*f+z*e+u*r-v*q+w*p

def determinant(a,b,c,d):
    return pairing(wedge(a,b),wedge(c,d))

def read_boundary(obj):
    vertices=[]
    faces=[]
    for row in Path(obj).read_text(encoding='utf-8-sig').splitlines():
        if row.startswith('v '):
            v=list(map(Q,row.split()[1:]))
            w=lcm(*(t.denominator for t in v))
            vertices.append(tuple(int(t*w) for t in v)+(w,))
        if row.startswith('f '):
            f=[int(x.split('/')[0])-1 for x in row.split()[1:]]
            assert len(f)==4 and len(set(f))==4 and min(f)>=0
            faces.append(f)
    assert set(range(len(vertices)))=={i for f in faces for i in f}
    return vertices,faces

def check_hull(points,vertices,faces):
    # This standalone verifier specializes to the convex warped example.
    assert points[:len(vertices)]==vertices
    assert len(vertices)==12 and len(faces)==10
    directed=Counter((a,b) for f in faces for a,b in zip(f,f[1:]+f[:1]))
    assert len(directed)==40
    assert all(n==1 and directed[b,a]==1 for (a,b),n in directed.items())
    volume6=Q(0)
    for f in faces:
        a,b,c,d=[vertices[i] for i in f]
        r=wedge(a,b)
        assert determinant(a,b,c,d)==0
        witness=next(v for i,v in enumerate(vertices) if i not in f)
        assert all(determinant(x,y,z,witness)>0 for x,y,z in combinations([a,b,c,d],3))
        for j,p in enumerate(points):
            if j not in f:
                assert pairing(r,wedge(c,p))>0,('support',j,f)
        o=(0,0,0,1)
        volume6+=Q(determinant(a,b,c,o),a[3]*b[3]*c[3])
        volume6+=Q(determinant(a,c,d,o),a[3]*c[3]*d[3])
    assert volume6>0
    return volume6/6

CUBE=((0,0,0,1),(1,0,0,1),(1,1,0,1),(0,1,0,1),
      (0,0,1,1),(1,0,1,1),(1,1,1,1),(0,1,1,1))

def tests():
    # In 70 choices of four vertices, skip the six diagonal sections of
    # the reference cube. Test all six actual facets and all 58 signed bases.
    terms=[]
    groups=set()
    planes=0
    for a,b,c,d in combinations(range(8),4):
        pts=[CUBE[i] for i in (a,b,c,d)]
        value=determinant(*pts)
        if value:
            groups.add(tuple(sum(p[i] for p in pts)-1 for i in range(3)))
        elif any(len({p[i] for p in pts})==1 for i in range(3)):
            planes+=1
        else:
            continue
        terms.append(((a,b),(c,d),(value>0)-(value<0)))
    assert len(terms)==64 and len(groups)==27 and planes==6
    pairs=sorted({x for a,b,_ in terms for x in (a,b)})
    return pairs,[(pairs.index(a),pairs.index(b),s) for a,b,s in terms]

def test_hexes(P,H):
    pairs,terms=tests()
    for idx,h in enumerate(H):
        C=[P[j] for j in h]
        W=[wedge(C[i],C[j]) for i,j in pairs]
        for i,j,s in terms:
            result=pairing(W[i],W[j])
            assert (result>0)-(result<0)==s,('hex',idx,pairs[i],pairs[j],s,result)

def count_edges_and_cuts(P,H):
    """Count distinct edges and the polygon sizes at z = 79/250."""
    edges = [(i, (i+1)%4) for i in range(4)]
    edges += [(i+4, j+4) for i,j in edges]
    edges += [(i, i+4) for i in range(4)]
    values = [250*z - 79*w for x,y,z,w in P]
    assert all(values), 'The section contains a vertex. This check needs a transverse cut.'
    above = np.asarray([v > 0 for v in values])
    crossings = np.zeros(len(H), dtype=np.uint8)
    # An unordered edge has a unique key since both indices are below len(P).
    assert len(P)**2 < 2**63
    keys = np.empty((12,len(H)), dtype=np.int64)
    for k,(i,j) in enumerate(edges):
        a,b = H[:,i],H[:,j]
        crossings += above[a] != above[b]
        keys[k] = np.minimum(a,b).astype(np.int64)*len(P) + np.maximum(a,b)
    sizes = np.bincount(crossings,minlength=7)
    assert len(sizes)==7 and not any(sizes[1:3])
    return len(np.unique(keys)), {k:int(sizes[k]) for k in range(3,7)}

def verify_exact(vtk=DEFAULT_VTK,obj=DEFAULT_OBJ,xyzw=None):
    vtk=Path(vtk)
    xyzw=Path(xyzw) if xyzw else vtk.with_suffix('.xyzw.gz')
    V,H=load_vtk(vtk)
    P=integer_points(xyzw)
    assert len(V)==len(P) and np.array_equal(V,np.asarray([(x/w,y/w,z/w)for x,y,z,w in P]))
    vertices,faces=read_boundary(obj)
    volume=check_hull(P,vertices,faces)
    quads,internal=check_incidence(H,faces)
    assert len(quads)==internal+len(faces)
    test_hexes(P,H)
    edges,section=count_edges_and_cuts(P,H)
    chi=len(P)-edges+len(quads)-len(H)
    assert chi==1
    return dict(edges=edges,quadrilaterals=len(quads),euler_characteristic=chi,
                section_z_79_over_250_by_sides=section,section_total=sum(section.values()),
                vtk_sha256=file_hash(vtk),xyzw_sha256=file_hash(xyzw),
                xyzw_bytes=xyzw.stat().st_size,source_obj_sha256=file_hash(obj),
                unique_primitive_points=len(P),max_integer_bits=max(v.bit_length()for p in P for v in p),
                hexahedra=len(H),internal_quads_opposite=internal,exterior_obj_quads=len(faces),
                planar_facet_incidences=6*len(H),strict_signed_minors=58*len(H),
                exact_positive_bernstein_coefficients=27*len(H),
                exact_volume_by_boundary=str(volume))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--vtk',type=Path,default=DEFAULT_VTK)
    parser.add_argument('--obj',type=Path,default=DEFAULT_OBJ)
    parser.add_argument('--xyzw',type=Path)
    args=parser.parse_args()
    start=time.perf_counter()
    info=verify_exact(args.vtk,args.obj,args.xyzw)
    from check_export import cell_quality
    info['display_coordinates'] = cell_quality(*load_vtk(args.vtk))
    print(json.dumps(info,indent=2))
    print('Elapsed %.2fs'%(time.perf_counter()-start))

if __name__=='__main__':
    main()
