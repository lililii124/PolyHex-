"""Recheck the small hand computations in the direct proof. Standard library only.
Does not read any input, file, original code, mesh, or tetrahedron connectivity.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:raise RuntimeError('Please enable assertions.')

def plus(u,v):return tuple(x+y for x,y in zip(u,v))
def times(k,u):return tuple(k*x for x in u)
def diff(u,v):return tuple(x-y for x,y in zip(u,v))
def cross(a,b):
    x,y,z=a;u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def ring(p):
    assert len(p)==4 and plus(p[0],p[2])==plus(p[1],p[3])
    n=cross(diff(p[1],p[0]),diff(p[3],p[0]))
    assert any(n)
    return n
def corners(a,b,c):
    o=times(Q(1,3),plus(plus(a,b),c))
    u=times(Q(1,6),diff(a,o));v=times(Q(1,12),diff(b,c))
    return [plus(o,u),plus(o,v),diff(o,u),diff(o,v)]

# (denominator, step vectors in the scale 72, positive multiples by step)
DATA=[
    (49,((6,-38,46),(24,-44,16),(-18,-30,-12)),
     ((14,7,14,21),(6,17,20,9),(29,25,15,19))),
    (89,((-42,-66,12),(-27,-11,43),(66,-26,-14)),
     ((29,15,35,49),(18,40,34,12),(42,34,20,28)))]
def pyramid(bit,display=False):
    X=[(-72,-72,0),(72,-72,0),(72,72,0),(-72,72,0)]
    tip=(0,0,72)
    D=corners(X[0],X[1],tip)
    Y=D[bit:]+D[:bit]
    R=[(x//12,y//12-12,12) for x,y,z in X]
    C=(0,Q(-144,11),Q(144,11))
    for x,r in zip(X,R):assert diff(x,C)==times(12,diff(r,C))
    den,steps,rows=DATA[bit]
    rr=[X,R];det=[]
    for w,m in zip(steps,rows):
        B=rr[-1];n=ring(B)
        assert min(m)>0 and m[0]+m[2]==m[1]+m[3]
        G=[plus(b,times(Q(t,den),w))for t,b in zip(m,B)]
        d=dot(n,w)
        assert d==dot(ring(G),w)>0
        assert w[2]-w[1]>0
        rr.append(G);det.append(str(d))
    assert rr[4]==Y
    zlow=min(z for f in rr[2:]for x,y,z in f)
    umax=max(z-y for x,y,z in rr[2])
    vmin=min(z-y for x,y,z in rr[3])
    assert max(z-y for f in rr[2:4]for x,y,z in f)==[Q(3258,49),Q(6168,89)][bit]
    assert all(-33<x<18 and -44<y<-16 and 14<z<35 for f in rr[2:4]for x,y,z in f)
    assert (zlow,umax,vmin)==[(18,54,Q(3006,49)),(Q(1248,89),Q(5424,89),Q(5904,89))][bit]
    assert det==[['6624','45216/7','3456'],['1728','150624/89','2304']][bit]
    for f in rr[1:4]:
        for x,y,z in f:
            assert 0<z<36 and -36<x<36 and y<0 and z-y<72
            assert max(abs(x),abs(y))+z<72
    assert all(-72<y<0 and abs(x)<72-z and z-y==72 for x,y,z in Y)
    assert zlow>12 and umax<vmin
    if display:
        print('P'+str(bit),'D',*det,'min z',zlow,'h(U)..h(V)',umax,vmin)
        for f in rr[2:4]:
            print('  ranges',*(f'{min(g)}..{max(g)}'for g in zip(*f)))
    return [[times(Q(1,72),p) for p in f]for f in rr]

def frame():
    # Barycentrics in the oriented frame (a,b,c).
    a,b,c=(1,0,0),(0,1,0),(0,0,1)
    p,q,r,s=corners(a,b,c)
    assert min(x for t in [p,q,r,s]for x in t)>0
    assert corners(a,c,b)==[p,s,r,q]
    tris=[(a,b,q),(b,c,r),(c,a,s),(a,q,p),(a,p,s),(b,r,q),(c,s,r)]
    areas=[dot(x,cross(y,z))for x,y,z in tris]
    center=times(Q(1,2),plus(p,r))
    inner=[dot(center,cross(x,y))for x,y in [(p,q),(q,r),(r,s),(s,p)]]
    assert min(areas+inner)>0 and sum(areas+inner)==1
    print('frame',*areas,'diamond',sum(inner))

def patch():
    A=[(0,0),(10,0),(0,10),(0,5)]
    B=[(2,2),(6,2),(2,6),(1,4)]
    def area(a,b):return a[0]*b[1]-a[1]*b[0]
    def vol(F):return sum(area(F[i-1],F[i])for i in range(4))
    faces=[B]+[[A[i],A[(i+1)%4],B[(i+1)%4],B[i]]for i in range(4)]
    assert sum(map(vol,faces))==vol(A)==100
    turns=[[area(diff(F[i],F[i-1]),diff(F[(i+1)%4],F[i]))for i in range(4)]for F in faces]
    assert min(map(min,turns))>0
    print('half-template, minimum signed turns',*map(min,turns))

if __name__=='__main__':
    frame()
    for bit in [0,1]:pyramid(bit,True)
    patch()
