"""Rational regression checks for the ten reference frusta of PolyHex.

Reads the integer data in Turns.lean and TetPlanes.lean. Enumerates
support planes independently, measures the volumes of the convex hulls,
and checks the closed contacts within each pyramid turn. Pure Python 3.11.
The Lean development makes no use of these numerical tests.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
FACES = ((0,3,7,4),(1,2,6,5),(0,1,5,4),(3,2,6,7),(0,1,2,3),(4,5,6,7))
EDGES = {tuple(sorted((q[i-1],q[i]))) for q in FACES for i in range(4)}


def check(p, message):
    if not p:
        raise ValueError(message)


def nums(text):
    return list(map(int, re.findall(r'-?\d+', text)))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def cross(x,y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def triple(a,b,c):
    return dot(a,cross(b,c))


def points(v, d):
    check(len(v)==12, "malformed quadrangle")
    return [tuple(Q(x,d) for x in v[j:j+3]) for j in range(0,12,3)]


def get_cases(src):
    t = (src/'Turns.lean').read_text(encoding='utf8')
    tet = (src/'TetPlanes.lean').read_text(encoding='utf8')
    source, target = [nums(tet.split('private def '+k+' ',1)[1].split('\n\n')[0])
                      for k in ('source','target')]
    check(len(source)==len(target)==24, "tetrahedron input rows")
    unit = [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
    cases = {}
    for name,at in [('fixed',12),('moving',0)]:
        cases[name] = (unit, [points(x[at:at+12],36) for x in (source,target)], Q(1,6))
    X,R,D = [points(nums(t.split('def '+k+' : Quad := ')[1].splitlines()[0]),1)
             for k in ('X','R','D')]
    for key,rot in [('straight',0),('shifted',1)]:
        r=nums(t.split('def '+key+' : Turn :=',1)[1].split('\n\n')[0])
        check(len(r)==28, "turn input rows")
        layers=[X,R]
        for i in range(1,28,9):
            w=r[i:i+3]
            m=r[i+3:i+7]
            layers.append([tuple(q+Q(k*z,r[0]) for q,z in zip(p,w))
                           for k,p in zip(m,layers[-1])])
        check(layers[-1]==D[rot:]+D[:rot], "terminal layer")
        cases[key]=(X+[(0,0,72)], layers, Q(144**2*72,3))
    return cases


def hull(v):
    check(len(set(v))==8, "repeated vertex")
    facets=set()
    for i,j,k in combinations(range(8),3):
        n=cross(sub(v[j],v[i]),sub(v[k],v[i]))
        if not any(n):
            continue
        signs=[dot(n,sub(x,v[i])) for x in v]
        if min(signs)==0 or max(signs)==0:
            facets.add(frozenset(i for i,s in enumerate(signs) if not s))
    check(facets==set(map(frozenset,FACES)), "unexpected maximal face")
    center=tuple(sum(a)/8 for a in zip(*v))
    volume=Q(0)
    for face in FACES:
        p=[v[i] for i in face]
        n=cross(sub(p[1],p[0]),sub(p[2],p[0]))
        check(all(dot(n,cross(sub(p[i-1],p[i-2]),sub(p[i],p[i-1])))>0
                  for i in range(4)), "nonconvex cycle")
        for i in (1,2):
            volume+=abs(triple(sub(p[0],center),sub(p[i],center),sub(p[i+1],center)))/6
    check(volume>0, "zero volume")
    return volume


def axes(a,b):
    for v in (a,b):
        for i,j,k,_ in FACES:
            yield cross(sub(v[j],v[i]),sub(v[k],v[i]))
    for i,j in EDGES:
        for k,l in EDGES:
            yield cross(sub(a[i],a[j]),sub(b[k],b[l]))


def separates(n,a,b):
    sa=[dot(n,x) for x in a]
    sb=[dot(n,x) for x in b]
    return max(sa)<min(sb) or max(sb)<min(sa)


def contacts(cells):
    for i,j in combinations(range(len(cells)),2):
        a,b=cells[i],cells[j]
        if i+1==j:
            check(a[4:]==b[:4], "unmatched plate")
            n=cross(sub(b[1],b[0]),sub(b[2],b[0]))
            check(max(dot(n,sub(x,b[0])) for x in a[:4])<0<
                  min(dot(n,sub(x,b[0])) for x in b[4:]), "wrong side of plate")
        else:
            check(any(separates(n,a,b) for n in axes(a,b)), "remote bodies touch")


def run(src=HERE/'formal'):
    data={}
    for key,(parent,layers,total) in get_cases(src).items():
        cells=[a+b for a,b in zip(layers,layers[1:])]
        volumes=[hull(v) for v in cells]
        contacts(cells)
        ratio=sum(volumes)/total
        check(0<ratio<1,"empty channel or remainder")
        data[key]={"layers":[[list(map(str,x)) for x in layer] for layer in layers],
                   "parent":[list(map(str,x)) for x in parent],
                   "volumes":list(map(str,volumes)), "fraction":str(ratio)}
    return data


if __name__=="__main__":
    data=run()
    print(json.dumps({k:dict(cells=len(d["volumes"]), volumes=d["volumes"],
                             channel_fraction=d["fraction"]) for k,d in data.items()},indent=2))
