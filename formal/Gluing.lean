import Init

/-!
# Gluing convex cell complexes along a common subcomplex

The parameter `seg x y z` means that z is on the open segment from x to y.
In an affine space take z = (1 - t)x + ty for some 0 < t < 1.
No coordinates, dimension, finiteness or choice of a relative interior
point are required in the argument below.
-/

namespace PolyHex.Gluing

universe u

abbrev Region (X : Type u) := X → Prop
abbrev Family (X : Type u) := Region X → Prop
abbrev Segment (X : Type u) := X → X → X → Prop

variable {X : Type u}

def meet (C D : Region X) : Region X := fun x => C x ∧ D x

def carrier (K : Family X) : Region X := fun x => ∃ C, K C ∧ C x

def together (L R : Family X) : Family X := fun C => L C ∨ R C

def Convex (seg : Segment X) (C : Region X) : Prop :=
  ∀ ⦃x y z⦄, C x → C y → seg x y z → C z

/-- The segment definition of a face. This includes the empty and improper faces. -/
structure Face (seg : Segment X) (C F : Region X) : Prop where
  subset : ∀ ⦃x⦄, F x → C x
  convex : Convex seg F
  endpoints : ∀ ⦃x y z⦄, C x → C y → seg x y z → F z → F x ∧ F y

variable {seg : Segment X} {C D S : Region X}

/-- A convex union of faces of a convex cell is itself a face.
Each point of S only needs one witnessing face contained in S. -/
theorem convex_union_of_faces
    (conv : Convex seg S)
    (cover : ∀ z, S z → ∃ F, Face seg C F ∧ F z ∧ ∀ x, F x → S x) :
    Face seg C S where
  subset := by
    intro z hz
    obtain ⟨_, face, hit, _⟩ := cover z hz
    exact face.subset hit
  convex := conv
  endpoints := by
    intro x y z hx hy hseg hz
    obtain ⟨_, face, hit, inside⟩ := cover z hz
    obtain ⟨fx, fy⟩ := face.endpoints hx hy hseg hit
    exact ⟨inside x fx, inside y fy⟩

/-- Both orders of contact are included because C and D range independently. -/
structure FaceToFace (seg : Segment X) (K : Family X) : Prop where
  convex : ∀ ⦃C⦄, K C → Convex seg C
  contact : ∀ ⦃C D⦄, K C → K D → Face seg C (meet C D)

/-- No contact between a left and a right cell is assumed here.
Only membership of interface cells and coverage of the common carrier are given. -/
structure Interface (L R I : Family X) : Prop where
  left : ∀ ⦃E⦄, I E → L E
  right : ∀ ⦃E⦄, I E → R E
  cover : ∀ ⦃z⦄, carrier L z → carrier R z → carrier I z

variable {L R I : Family X}

theorem Interface.flip (h : Interface L R I) : Interface R L I where
  left := h.right
  right := h.left
  cover := by
    intro z hr hl
    exact h.cover hl hr

/-- The full closed intersection with a cell on the other side is one face.
Use any common cell E containing z. First force x and y into E, then into D. -/
theorem cross_face (left : FaceToFace seg L) (right : FaceToFace seg R)
    (shared : Interface L R I) (inL : L C) (inR : R D) :
    Face seg C (meet C D) where
  subset := by
    intro _ h
    exact h.1
  convex := by
    intro x y z hx hy hseg
    exact ⟨left.convex inL hx.1 hy.1 hseg, right.convex inR hx.2 hy.2 hseg⟩
  endpoints := by
    intro x y z cx cy hseg hz
    obtain ⟨E, interfaceCell, ez⟩ :=
      shared.cover ⟨C, inL, hz.1⟩ ⟨D, inR, hz.2⟩
    have ce := left.contact inL (shared.left interfaceCell)
    have ed := right.contact (shared.right interfaceCell) inR
    obtain ⟨ex, ey⟩ := ce.endpoints cx cy hseg ⟨hz.1, ez⟩
    obtain ⟨dx, dy⟩ := ed.endpoints ex.2 ey.2 hseg ⟨ez, hz.2⟩
    exact ⟨⟨cx, dx.2⟩, ⟨cy, dy.2⟩⟩

/-- The union has the face-to-face property for all pairs of cells. -/
theorem glue (left : FaceToFace seg L) (right : FaceToFace seg R)
    (shared : Interface L R I) : FaceToFace seg (together L R) where
  convex := by
    intro A h
    cases h with
    | inl hL => exact left.convex hL
    | inr hR => exact right.convex hR
  contact := by
    intro A B hA hB
    cases hA with
    | inl a =>
      cases hB with
      | inl b => exact left.contact a b
      | inr b => exact cross_face left right shared a b
    | inr a =>
      cases hB with
      | inl b => exact cross_face right left shared.flip a b
      | inr b => exact right.contact a b

/-- Include every nonempty face when recording a complete complex. -/
structure Complex (seg : Segment X) (K : Family X) extends FaceToFace seg K : Prop where
  closedFaces : ∀ ⦃C F⦄, K C → Face seg C F → (∃ x, F x) → K F

theorem glue_complex (left : Complex seg L) (right : Complex seg R)
    (shared : Interface L R I) : Complex seg (together L R) where
  toFaceToFace := glue left.toFaceToFace right.toFaceToFace shared
  closedFaces := by
    intro A F hA face nonempty
    cases hA with
    | inl a => exact Or.inl (left.closedFaces a face nonempty)
    | inr a => exact Or.inr (right.closedFaces a face nonempty)

/- The alternative argument used in the paper. A relative interior point
   has the following extension property. The earlier proofs do not use it. -/

structure Radial (seg : Segment X) (S : Region X) (z : X) : Prop where
  member : S z
  extend : ∀ x, S x → x = z ∨ ∃ y, S y ∧ seg x y z

variable {z : X} {E : Region X}

theorem radial_inclusion (atZ : Radial seg S z) (inside : ∀ x, S x → C x)
    (face : Face seg C (meet C D)) (dz : D z) : ∀ x, S x → D x := by
  intro x sx
  cases atZ.extend x sx with
  | inl eq => exact eq.symm ▸ dz
  | inr longer =>
    obtain ⟨y, sy, segment⟩ := longer
    have ends := face.endpoints (inside x sx) (inside y sy) segment
      ⟨inside z atZ.member, dz⟩
    exact ends.1.2

/-- If z is relative interior to the intersection and to an interface cell E,
    that very cell is the intersection, expressed pointwise. -/
theorem identify_common_cell (left : FaceToFace seg L) (right : FaceToFace seg R)
    (shared : Interface L R I) (inL : L C) (inR : R D) (onI : I E)
    (center : Radial seg (meet C D) z) (patch : Radial seg E z) :
    ∀ x, meet C D x ↔ E x := by
  have eL := shared.left onI
  have eR := shared.right onI
  have toE := radial_inclusion center (fun _ hx => hx.1) (left.contact inL eL) patch.member
  have toC := radial_inclusion patch (fun _ hx => hx) (left.contact eL inL) center.member.1
  have toD := radial_inclusion patch (fun _ hx => hx) (right.contact eR inR) center.member.2
  exact fun x => ⟨toE x, fun ex => ⟨toC x ex, toD x ex⟩⟩

#print axioms convex_union_of_faces
#print axioms cross_face
#print axioms glue
#print axioms glue_complex
#print axioms radial_inclusion
#print axioms identify_common_cell

namespace Counts

abbrev Tet := Nat × Nat × Nat × Nat
abbrev Edge := Nat × Nat

-- Decimal decoding of PA, TA and TB in paper/newtables.tex, in printed order.
def PA : List Tet :=
  [(1,0,18,34), (0,1,22,30), (1,0,14,30), (0,1,14,34), (0,3,4,24),
   (0,4,20,36), (0,4,21,24), (4,0,21,25), (0,4,9,25), (4,0,9,32),
   (0,4,16,32), (4,0,16,36), (0,17,18,34), (17,0,20,36), (17,0,33,34),
   (0,17,33,36), (21,0,22,25), (22,0,9,25), (0,22,9,30), (0,9,29,30),
   (9,0,29,32), (0,13,14,30), (13,0,14,34), (13,0,16,32), (0,13,16,36),
   (13,0,29,30), (0,13,29,32), (0,13,33,34), (13,0,33,36), (2,1,4,22),
   (4,1,19,35), (1,4,22,15), (1,4,15,35), (1,18,19,34), (19,1,34,35),
   (22,1,15,30), (1,14,15,30), (14,1,15,34), (1,15,34,35), (3,2,4,24),
   (4,2,22,23), (4,2,23,24), (5,4,8,24), (4,5,8,28), (4,5,21,24),
   (5,4,21,25), (5,4,25,28), (4,7,8,24), (7,4,8,28), (7,4,22,23),
   (4,7,22,27), (7,4,23,24), (4,7,27,28), (4,19,20,36), (19,4,35,36),
   (4,22,11,27), (22,4,11,31), (4,22,15,31), (9,4,12,28), (4,9,12,32),
   (4,9,25,28), (4,11,12,28), (11,4,12,32), (11,4,27,28), (4,11,31,32),
   (4,15,16,32), (15,4,16,36), (15,4,31,32), (4,15,35,36), (6,5,22,26),
   (5,21,22,25), (22,5,25,26), (7,6,22,26), (22,7,26,27), (9,22,25,26),
   (9,22,26,30), (11,22,26,27), (22,11,26,30), (22,11,30,31), (15,22,30,31),
   (10,9,26,30), (11,10,26,30)]

def TA : List Tet :=
  [(0,1,5,13), (1,0,9,13), (0,2,3,7), (3,0,7,15), (0,3,11,15),
   (4,0,5,13), (0,4,7,15), (0,4,12,13), (4,0,12,15), (0,8,9,13),
   (8,0,11,15), (8,0,12,13), (0,8,12,15), (2,1,3,6), (1,3,6,14),
   (3,1,10,14), (5,1,6,13), (1,6,13,14), (1,9,10,13), (10,1,13,14),
   (3,2,6,7), (6,3,7,15), (3,6,14,15), (3,10,11,15), (10,3,14,15)]

def TB : List Tet :=
  [(0,1,5,13), (1,0,9,13), (0,2,3,11), (2,0,7,15), (0,2,11,15),
   (4,0,5,13), (0,4,7,15), (0,4,12,13), (4,0,12,15), (0,8,9,13),
   (8,0,11,15), (8,0,12,13), (0,8,12,15), (2,1,3,10), (1,2,6,14),
   (2,1,10,14), (5,1,6,13), (1,6,13,14), (1,9,10,13), (10,1,13,14),
   (3,2,10,11), (6,2,7,15), (2,6,14,15), (2,10,11,15), (10,2,14,15)]

def pyramidColor (i : Nat) : Nat :=
  if i < 5 then i % 2 else if i < 21 then (i - 5) % 2 else 1

def passageColor (white i : Nat) : Nat :=
  if i < 4 then (if i = white then 1 else 0) else if i < 12 then i % 2 else 1

def profile (col : Nat → Nat) (ts : List Tet) : Nat × Nat × Nat :=
  let w := ts.map fun (a, b, c, d) => col a + col b + col c + col d
  (w.count 2, w.count 1 + w.count 3, w.count 0 + w.count 4)

def zeroEdges (col : Nat → Nat) (ts : List Tet) : List Edge :=
  let edges := ts.flatMap fun (a, b, c, d) => [(a,b), (a,c), (a,d), (b,c), (b,d), (c,d)]
  (edges.filterMap fun (i, j) =>
    if col i == col j then some (min i j, max i j) else none).eraseDups

-- On a reference parent, two endpoints of an edge are on the same outer
-- face exactly when their indices belong to one of the following lists.
def onBoundary (faces : List (List Nat)) (e : Edge) : Bool :=
  faces.any fun f => f.contains e.1 && f.contains e.2

def pyramidFaces : List (List Nat) :=
  [[0,1,2,3], [0,1,4,17,18,19,20], [1,2,4], [2,3,4], [3,0,4]]

def passageFaces : List (List Nat) :=
  [[0,1,2,4,5,6,7], [0,1,3,8,9,10,11], [0,2,3], [1,2,3]]

def edgeCounts (col : Nat → Nat) (faces : List (List Nat)) (ts : List Tet) : Nat × Nat :=
  let zeros := zeroEdges col ts
  (zeros.length, (zeros.filter fun e => !(onBoundary faces e)).length)

set_option maxRecDepth 4096 in
theorem table_profiles :
    profile pyramidColor PA = (56, 26, 0) ∧
    profile (passageColor 2) TA = (22, 3, 0) ∧
    profile (passageColor 3) TB = (22, 3, 0) := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem table_zero_edges :
    edgeCounts pyramidColor pyramidFaces PA = (55, 50) ∧
    edgeCounts (passageColor 2) passageFaces TA = (18, 9) ∧
    edgeCounts (passageColor 3) passageFaces TB = (18, 9) := ⟨rfl, rfl, rfl⟩

-- Each listed tetrahedron is kept in the graph-based refinement.
def cycleStep (e g : Edge) : Bool :=
  pyramidColor e.1 == pyramidColor e.2 &&
  pyramidColor g.1 == pyramidColor g.2 &&
  pyramidColor e.1 != pyramidColor g.1 &&
  PA.any fun (a, b, c, d) =>
    [e.1, e.2, g.1, g.2].all fun i => [a, b, c, d].contains i

theorem table_cycle :
    cycleStep (0,4) (21,24) = true ∧ cycleStep (21,24) (4,5) = true ∧
    cycleStep (4,5) (21,25) = true ∧ cycleStep (21,25) (0,4) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms table_profiles
#print axioms table_zero_edges
#print axioms table_cycle

/- Natural-number consequences of the finite template counts. The geometry
   of the tables and the assumed incidence counts are separate obligations. -/

def reflectionCost (facets rim : Nat) : Nat := 2 * facets + rim
def frustumCost := reflectionCost (16 * 10 + 2) 8
def tetraCost := reflectionCost (4 * 10) 6

-- In one matched pair there are two PA, one TA, one TB and two ordinary cells.
abbrev Profile := Nat × Nat × Nat

def combine (p a b : Profile) : Profile :=
  (2 * p.1 + a.1 + b.1, 2 * p.2.1 + a.2.1 + b.2.1 + 2,
   2 * p.2.2 + a.2.2 + b.2.2)

def balanced := 2 * 56 + 22 + 22
def unbalanced := 2 * 26 + 3 + 3 + 2
def terminal := balanced + 3 * unbalanced
def frusta := 2 * 4 + 2
def hexes (pairs : Nat) := pairs * (frusta * frustumCost + terminal * tetraCost)

theorem pair_profile :
    combine (profile pyramidColor PA) (profile (passageColor 2) TA)
      (profile (passageColor 3) TB) = (balanced, unbalanced, 0) := by
  rw [table_profiles.1, table_profiles.2.1, table_profiles.2.2]
  rfl

theorem local_counts : frustumCost = 332 ∧ tetraCost = 86 ∧
    balanced = 156 ∧ unbalanced = 60 ∧ terminal = 336 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem hexes_per_face (pairs : Nat) : hexes pairs = pairs * 2 * 16108 := by
  have regroup (a b c : Nat) : a * (b * c) = a * b * c := by
    induction c with
    | zero => rfl
    | succ c ih =>
      exact (Nat.mul_add a (b * c) b).trans (congrArg (fun n => n + a * b) ih)
  exact regroup pairs 2 16108

theorem five_pairs : hexes 5 = 161080 := rfl

-- Seven spokes aq, bq, br, cr, cs, as, ap of the marked-triangle frame.
-- The marked vertex and aperture corners p and r have color zero.
def frameZeros (b c : Nat) : Nat :=
  let labels : List (Nat × Nat) := [(0,1), (b,1), (b,0), (c,0), (c,1), (0,1), (0,0)]
  (labels.filter fun e => e.1 == e.2).length

-- Count one copy of each frame. Besides the edges internal to the parents,
-- count the three coarse edges sO, sa, sd and one new edge per 3+1 split.
-- Edges from O to the black boundary vertices are shared across pairs.
def zeroCount (pairs blackCorners : Nat) : Nat :=
  let p := (edgeCounts pyramidColor pyramidFaces PA).2
  let a := (edgeCounts (passageColor 2) passageFaces TA).2
  let b := (edgeCounts (passageColor 3) passageFaces TB).2
  let frames := frameZeros 1 0 + frameZeros 0 0 + frameZeros 1 0
  blackCorners + pairs * (2 * p + a + b + frames + 3 + unbalanced)

theorem zero_count_formula (pairs blackCorners : Nat) :
    zeroCount pairs blackCorners = blackCorners + pairs * 190 := by
  unfold zeroCount
  rw [table_zero_edges.1, table_zero_edges.2.1, table_zero_edges.2.2]
  rfl

theorem five_pair_zero_count : zeroCount 5 6 = 956 := zero_count_formula 5 6

-- One inner copy per half and the common projection on the mirror.
def reflectionVertices (facets rim : Nat) : Nat := 3 * (facets + 2 + rim) / 2

-- Boundary corners, kernel point, and per pair one apex, six internal
-- pyramid rings, three openings, and four fixed points on each frustum.
def coarseVertices (pairs : Nat) : Nat :=
  2 * pairs + 2 + 1 + pairs * (1 + 6 * 4 + 3 * 4 + frusta * 4)

-- Monochromatic faces have two incident 3+1 tetrahedra. All exterior
-- triangles are mixed, and every terminal tetrahedron has four mixed faces.
def centers (pairs : Nat) := pairs * unbalanced / 2
def triangles (pairs : Nat) := pairs * (4 * terminal + 16 * frusta) / 2

def vertices (pairs zeroEdges : Nat) : Nat :=
  coarseVertices pairs + centers pairs + zeroEdges + 9 * triangles pairs +
  pairs * terminal * reflectionVertices 40 6 +
  pairs * frusta * reflectionVertices 162 8

theorem five_pair_vertex_formula (zeroEdges : Nat) :
    vertices 5 zeroEdges = 168248 + zeroEdges := by
  change 548 + zeroEdges + 33840 + 120960 + 12900 = 168248 + zeroEdges
  rw [Nat.add_comm 548 zeroEdges, Nat.add_assoc zeroEdges, Nat.add_assoc zeroEdges,
      Nat.add_assoc zeroEdges, Nat.add_comm zeroEdges]

theorem five_pair_counts :
    coarseVertices 5 = 398 ∧ centers 5 = 150 ∧ triangles 5 = 3760 ∧
    vertices 5 (zeroCount 5 6) = 169204 ∧
    (6 * hexes 5 + 10) / 2 = 483245 ∧
    vertices 5 (zeroCount 5 6) + 483245 - hexes 5 - 1 = 491368 := by
  rw [five_pair_zero_count]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms pair_profile
#print axioms local_counts
#print axioms hexes_per_face
#print axioms five_pairs
#print axioms zero_count_formula
#print axioms five_pair_zero_count
#print axioms five_pair_vertex_formula
#print axioms five_pair_counts

end Counts

end PolyHex.Gluing
