# PolyHex supplementary constructions

[Chinese guide](README.zh-CN.md) · [Construction and cost](Relay.md) · [Exact cell checks](best-report.json) · [Tests](tests.json) · [Counting lemmas](PrismCounts.lean)

This anonymous research supplement studies smaller convex, planar-faced hexahedral meshes with the original boundary complex kept intact. It includes AI-assisted derivations and code. The geometric arguments are open for independent review. The [v1.2.0 proof](../../formal/README.md) and its bound of $385568T$ remain unchanged.

## The warped bicuboid

[Input](warped.json) gives twelve vertices and ten oriented quadrilaterals. [The recipe](best.json) makes 5,982 cells in 81 blocks. The largest block has 110 cells. [The checker](check.py) reconstructs one block at a time. It verifies strict supports, planarity, opposite oriented facet cycles, equality to the prescribed boundary, exact volume $4186/3$ and 230,303 pairs of closed cells within blocks. It checks 1,386 inter-block facet pairs by their physical vertices. The [coverage argument](Prism.md) explains how oriented cancellation and a local path give conformity across blocks.

[An independent enumeration](family.py) reads only the original input. The [forty witnesses](family.json) force at least one correction in every matching and colouring. Together with the construction they give an exact minimum of 5,982 **within the fixed menu of Relay Sections 1–4**. Other subdivisions are outside this lower bound. See [the scope of the result](Relay.md#7-a-sharp-count-for-the-fixed-template-family-on-one-input).

## General inputs

Use a compact connected embedded polyhedral three-manifold whose entire boundary consists of strictly convex planar quadrilaterals meeting face to face. Multiple boundary components, cavities, handles and concavities are allowed. The [two conditions of Theorem 1](../../README.md) are required. For any compatible comparison triangulation of size $T$ with one diagonal per prescribed face and $F$ prescribed faces, our proposed construction gives

$$2H+7595F\le81854T.$$

[General.md](General.md) constructs local star-shaped pieces and bounds the total number of their boundary facets. [Prism.md](Prism.md) describes the reference construction. [Saddle.md](Saddle.md) allows independent triangle weights. [Relay.md](Relay.md) specifies repairs and proves the proposed count. [Lean 4.14.0](PrismCounts.lean) checks numerical deductions from explicit input hypotheses. The new geometry and the derivation of the combinatorial input data have not been formalized. See the [axiom report](lean-audit.txt).

The automatic path tries small direct meshes, [local inset recovery](Six.md), a strict kernel and then a general tetrahedral construction. The small-star search limit is 60 faces. In the general path the limit applies to individual derived stars. Large plans are counted without creating a complete HEX8 array. The planner still stores its intermediate triangulation and constraints. The [regression](regression.py) samples one actual cell per large plan. The method has no guarantee on conditioning, element quality, run time or global size optimality.

## Reproduce

Run the following commands in this directory with Python 3.11 and its standard library. Lean needs only Init. No downloads are required by the programs.

~~~sh
python -B solve.py warped.json -o reproduced.json
python -B check.py best.json
python -B prism.py best.json --cell 5981
python -B family.py
python -B check_saddle.py
python -B six_cases.py
python -B auto.py ring-skew.json --cell 5
python -B auto.py seeds/annulus.json --mode general --cell 5
python -B regression.py --full
lean -j 1 -DwarningAsError=true PrismCounts.lean
~~~

Use exact integer or rational-string triples in points and outward-oriented zero-based cycles in boundary. Cavity normals point into the cavity. Input embedding, manifold validity and the geometric validity of any supplied tetrahedralization are preconditions. The seed mode accepts tetrahedra. The general mode starts from the boundary alone. Internal locks are unsupported.

Open [Section.html](Section.html) and [Demo.html](Demo.html) locally in a browser after downloading the directory. They use floating point for display. The slice at $z=37/101$ is computed from actual cells. Each frame of the inset viewer is a complete mesh for its then-current boundary. [Exact final meshes](ring-meshes.json) use VTK HEX8 order. Run view.py and demo.py to rebuild the pages. [SHA256SUMS](SHA256SUMS) covers the files in this directory except itself.
