# Ten cells in the end prism

Use homogeneous lifts with $A+cC=bB+dD$ and $X_*=2A+bB+O$, $Y_*=A+2bB+O$. Write $V=dD-A=cC-bB$ and $T=A+bB+O$. The four vectors $A,bB,V,T$ are a basis because the original base is strictly convex and the apex lies off its plane. In coordinates on this basis use the affine chart in which the first two coordinates sum to one. In that chart the two triangular ends of the prism are

$$
(A,dD,X_*)=(A,A+V,A+T),\qquad
(bB,cC,Y_*)=(bB,bB+V,bB+T).
$$

They are translates by $bB-A$. Both the product chart and the physical chart have positive denominators throughout the prism cone away from the origin, as can be checked on its six extreme rays.

Use the ten-quad patch on each end. The homogeneous weights for $A,D,X$ are $1,d,3+b$ and those for $B,C,Y$ are $b,c,2+2b$. In the product chart all patch weights are therefore one. The two fully subdivided triangles differ by the same translation. Extrude every quadrilateral along that translation. The ten products are convex planar-faced hexahedra, their union is the prism, and their intersections are products of common faces with the interval. On the four lateral panels this yields exactly $ABCD$, $ABYX$, $DCM_C M_D$ and $XYM_C M_D$, where $M_D,M_C$ are the weighted split points on $DX,CY$. The inverse chart preserves all these incidences and strict supports.

The only changed weight is the singleton at $B$ on $BCY$. The adjacent $BCOY$ tetrahedron uses the identical patch. Its involution fixes $B$ and exchanges $C,Y$ with their given weights, so this positive singleton is free. The patch is unchanged on all three of its boundary edges. All other interfaces, including the opening, retain their former coordinates. Each end saves $54-10=44$ cells. The construction uses rational operations for rational inputs.
