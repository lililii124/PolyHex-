"""Plot two views of a plane cut through the exported HEX8 mesh."""
from pathlib import Path
from argparse import ArgumentParser

import numpy as np
import matplotlib as mpl
mpl.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
from matplotlib.patches import Rectangle
from verify_exact import load_vtk, DEFAULT_VTK

Z = 0.316
EDGES = np.array([(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),
                  (0,4),(1,5),(2,6),(3,7)])

def section(vtk=DEFAULT_VTK):
    points, cells = load_vtk(vtk)
    assert np.min(abs(points[:,2] - Z)) > 1e-7
    z = points[cells,2]
    selected = cells[(z.min(1) < Z) & (z.max(1) > Z)]
    polygons = []
    for cell in selected:
        ends = np.sort(cell[EDGES], axis=1)
        a, b = points[ends[:,0]], points[ends[:,1]]
        hit = (a[:,2] < Z) != (b[:,2] < Z)
        a, b = a[hit], b[hit]
        t = (Z-a[:,2]) / (b[:,2]-a[:,2])
        xy = a[:,:2] + (b[:,:2]-a[:,:2])*t[:,None]
        assert 3 <= len(xy) <= 6
        dx, dy = (xy-xy.mean(0)).T
        polygons.append(xy[np.argsort(np.arctan2(dy,dx))])
    return polygons

def paper_plot(output, box, vtk=DEFAULT_VTK):
    polys = section(vtk)
    print('Intersected cells:', len(polys))
    print('Number of sides:', np.bincount([len(p) for p in polys]))
    x, y, w = box
    mpl.rcParams.update({'pdf.fonttype':42,'font.size':9,'font.family':'DejaVu Sans'})
    fig, ax = plt.subplots(1,2,figsize=(6.1,3.03))
    fig.subplots_adjust(left=.004,right=.996,top=.996,bottom=.008,wspace=.10)
    pal = {3:'#fbe3be',4:'#def2ef',5:'#c5dce9',6:'#d7c9ed'}
    for i, (xs, ys) in enumerate([((-13.5,13.5),(-13.5,13.5)),((x,x+w),(y,y+w))]):
        p = [u for u in polys if u[:,0].max()>=xs[0] and u[:,0].min()<=xs[1] and
             u[:,1].max()>=ys[0] and u[:,1].min()<=ys[1]]
        ax[i].add_collection(PolyCollection(p,facecolors=[pal[len(u)] for u in p],
                                               edgecolors='#193653',linewidths=(.135,.35)[i],
                                               joinstyle='round'))
        ax[i].set_xlim(*xs)
        ax[i].set_ylim(*ys)
        ax[i].set_aspect('equal')
        ax[i].set_xticks([])
        ax[i].set_yticks([])
        for s in ax[i].spines.values():
            s.set_visible(i==1)
            s.set_color('#ae4e16')
            s.set_linewidth(.95)
    for color, lw in [('white',2.6),('#ae4e16',1.3)]:
        ax[0].add_patch(Rectangle((x,y),w,w,linewidth=lw,edgecolor=color,facecolor='none'))
    fig.savefig(output,metadata={'Creator':'PolyHex','CreationDate':None,'Title':'Bicuboid section at z = 0.316'})

if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--output',type=Path,default=Path('section.pdf'))
    parser.add_argument('--box',nargs=3,type=float,default=[-6.25,5.4,4.3])
    parser.add_argument('--vtk',type=Path,default=DEFAULT_VTK)
    args = parser.parse_args()
    paper_plot(args.output, args.box, args.vtk)
