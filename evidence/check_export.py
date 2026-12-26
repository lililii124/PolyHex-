"""Independent incidence and floating-point checks on the exported legacy VTK."""
from pathlib import Path
from itertools import product
import hashlib
import numpy as np

def file_hash(path):
    H=hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):
            H.update(block)
    return H.hexdigest()

def scale_norm(A):
    return np.sqrt(np.sum(A*A,axis=-1))

def cell_quality(V,H,batch=4096):
    # VTK local edge order. The first index of each bilinear parameter varies fastest.
    ex=((0,1),(3,2),(4,5),(7,6))
    ey=((0,3),(1,2),(4,7),(5,6))
    ez=((0,4),(1,5),(3,7),(2,6))
    EDGES=np.asarray(ex+ey+ez)
    FACES=np.asarray(((0,3,2,1),(4,5,6,7),(0,1,5,4),(1,2,6,5),(2,3,7,6),(3,0,4,7)))
    grp=np.array([9*(j%2+k%2)+3*(i%2+k//2)+(i//2+j//2)
                  for i,j,k in product(range(4),repeat=3)])
    order=np.argsort(grp)
    count=np.bincount(grp)
    start=np.cumsum(count)-count
    lower,corner,scaled,volume=[np.empty(len(H),float)for i in range(4)]
    local_corner=np.empty(len(H),dtype=np.int8)
    max_off,max_relative=0.,0.
    for i in range(0,len(H),batch):
        s=slice(i,min(i+batch,len(H)))
        U=V[H[s]]
        D=U[:,EDGES[:,1]]-U[:,EDGES[:,0]]
        cross=np.cross(D[:,:4,None,:],D[:,None,4:8,:]).reshape(-1,16,3)
        T=np.matmul(cross,D[:,8:12].transpose(0,2,1)).reshape(-1,64)
        coeff=np.add.reduceat(T[:,order],start,axis=1)/count[None,:]
        assert coeff.shape[1]==27 and np.isfinite(coeff).all()
        lower[s]=coeff.min(axis=1)
        volume[s]=coeff.sum(axis=1)/27
        length=scale_norm(D)
        assert np.min(length)>0
        scaled[s]=lower[s]/np.prod(length.reshape(-1,3,4).max(axis=2),axis=1)
        ratios=[]
        for u,v,w in product(range(2),repeat=3):
            ratios.append(coeff[:,18*u+6*v+2*w]/
                          (length[:,v+2*w]*length[:,4+u+2*w]*length[:,8+u+2*v]))
        ratios=np.stack(ratios)
        corner[s]=np.min(ratios,axis=0)
        local_corner[s]=np.asarray([0,4,3,7,1,5,2,6])[np.argmin(ratios,axis=0)]
        for a,b,c,d in FACES:
            E=U[:,b]-U[:,a]
            F=U[:,c]-U[:,a]
            G=U[:,d]-U[:,a]
            N=np.cross(E,F)
            error=np.abs((N*G).sum(axis=1))/scale_norm(N)
            max_off=max(max_off,float(error.max()))
            max_relative=max(max_relative,float((error/scale_norm(G)).max()))
    assert lower.min()>0 and corner.min()>0 and volume.min()>0
    worst=int(corner.argmin())
    iv=int(local_corner[worst])
    node=int(H[worst,iv])
    return dict(positive_bernstein_coefficients=27*len(H),
                min_det_jacobian_lower_bound=float(lower.min()),
                min_hex_volume=float(volume.min()),max_hex_volume=float(volume.max()),
                min_corner_scaled_jacobian=float(corner.min()),
                median_worst_corner_scaled_jacobian=float(np.median(corner)),
                min_scaled_jacobian_lower_bound=float(scaled.min()),
                worst_corner_hex_zero_based=worst,worst_corner_local_zero_based=iv,
                worst_corner_node_zero_based=node,worst_corner_xyz=V[node].tolist(),
                volume_double=float(volume.sum()),max_quad_plane_distance=max_off,
                max_normalized_quad_plane_distance=max_relative)

def canon(A):
    return np.take_along_axis(A,(np.argmin(A,axis=1)[:,None]+np.arange(4))%4,axis=1)

def check_incidence(H,bd):
    FACES=np.asarray(((0,3,2,1),(4,5,6,7),(0,1,5,4),(1,2,6,5),(2,3,7,6),(3,0,4,7)))
    U=H[:,FACES].reshape(-1,4)
    K=np.sort(U,axis=1)
    p=np.lexsort(K.T[::-1])
    K=K[p]
    same=np.all(K[:-1]==K[1:],axis=1)
    assert not (same[:-1]&same[1:]).any(),'face incident to >2 cells'
    ix=np.flatnonzero(same)
    L=U[p[ix]]
    R=U[p[ix+1]]
    assert np.array_equal(canon(L),canon(R[:,::-1])),'non-opposite internal incidence'
    one=~(np.r_[same,False]|np.r_[False,same])
    outside=canon(U[p[one]])
    assert set(map(tuple,outside))==set(map(tuple,canon(np.asarray(bd))))
    return np.vstack([L,outside]),len(L)
