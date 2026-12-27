import ExactSkin
import FacetPairs
import Charts
import SelectedEdges

/-!
# Assembling local fillings and stating the missing construction

This file derives the required geometric output from separate local meshes,
pointwise common-face witnesses, and exact facet mates. A bijection merely
numbers cells. It has no assumptions about their intersections. The closing
reduction isolates two open production steps.
-/

namespace PolyHex.Prescribed
open Set Cubical
variable {F q T : ℕ} {K : Set X} {Q : Grid K F q}

structure Pieces (K : Set X) where
  n : ℕ
  region : Fin n → Set X
  cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ region i
  count : Fin n → ℕ
  part : ∀ i, Mesh (region i) (Fin (count i))
  interfaces : Assembly.Interfaces region (localBodies part)
  H : ℕ
  index : Fin H ≃ (Σ i, Fin (count i))
  full : ∀ i a, (interior ((part i).cell a).body).Nonempty
  witness : ∀ i a, ∃ x ∈ ((part i).cell a).body, ∀ j b, x ∈ ((part j).cell b).body →
    (⟨j,b⟩ : Σ t, Fin (count t)) = ⟨i,a⟩
  side : Pairing.Place H → Quad
  distinct : ∀ c, Function.Injective (fun r => (side (c,r)).body)
  local_facets : ∀ c S,
    Facet ((part (index c).1).cell (index c).2).body S ↔ ∃ r, (side (c,r)).body = S

namespace Pieces
variable (P : Pieces K)

def combined : Mesh K (Fin P.H) where
  cell c := (P.part (P.index c).1).cell (P.index c).2
  cover := by
    intro x
    rw [P.cover]
    constructor
    · rintro ⟨i,h⟩
      obtain ⟨a,ha⟩ := ((P.part i).cover x).mp h
      refine ⟨P.index.symm ⟨i,a⟩,?_⟩
      exact Eq.mpr (congrArg (fun z : Σ t, Fin (P.count t) =>
        x ∈ ((P.part z.1).cell z.2).body) (P.index.apply_symm_apply ⟨i,a⟩)) ha
    · rintro ⟨c,h⟩
      exact ⟨_,(P.part (P.index c).1).subset (P.index c).2 h⟩
  meet := fun i j => (assemble_cubical P.part P.interfaces P.cover).meet (P.index i) (P.index j)

theorem separate : Function.Injective (fun i => (P.combined.cell i).body) := by
  intro a b eq
  obtain ⟨x,h,only⟩ := P.witness (P.index b).1 (P.index b).2
  apply P.index.injective
  exact only _ _ (show x ∈ (P.combined.cell a).body from
    (show (P.combined.cell b).body = (P.combined.cell a).body from eq.symm) ▸ h)

def produce (t : Pairing.Table Q P.side) : Output Q where
  H := P.H
  I := t.I
  mesh := P.combined
  full := fun i => P.full _ _
  separate := P.separate
  inc := t.inc
  face := t.face
  ids := t.ids
  slots := by
    intro i a b eq
    apply P.distinct i
    exact (t.names i a).symm.trans
      ((congrArg (fun j => (t.face j).body) eq).trans (t.names i b))
  listed := by
    intro i S
    rw [show (P.combined.cell i).body =
      ((P.part (P.index i).1).cell (P.index i).2).body from rfl,P.local_facets]
    exact exists_congr fun r => by rw [t.names]
  boundary := t.boundary

def Rational : Prop := ∀ i a u, RationalPoint (((P.part i).cell a).corner u)

theorem realize (pairs : Pairing.Mates Q P.side) :
    ∃ M : Output Q, M.H = P.H ∧ (P.Rational → M.Rational) ∧
    List.ofFn M.mesh.cell = List.ofFn P.combined.cell := by
  obtain ⟨tab⟩ := Pairing.enumerate pairs
  exact ⟨P.produce tab,rfl,fun h _ u => h _ _ u,rfl⟩

end Pieces

/-- Applied to any concrete assembly, these tests use the topological frontier
    in Euclidean space. None are required as premises on global slot numbers. -/
def ExactBoundary (Q : Grid K F q) (M : Output Q) : Prop :=
  (∀ x, (x ∈ frontier K ∧ ∃ i, x ∈ range (M.mesh.cell i).corner) ↔
    ∃ f, x ∈ range (Q.quad f).v) ∧
  (∀ x y, (M.mesh.Edge x y ∧ segment ℝ x y ⊆ frontier K) ↔
    ∃ j, TriangleSystem.Joins (Q.edges j) x y) ∧
  (∀ S, ((∃ i, Facet (M.mesh.cell i).body S) ∧ S ⊆ frontier K) ↔
    ∃ f, S = (Q.quad f).body)

theorem Output.exact (M : Output Q) (compact : IsCompact K) : ExactBoundary Q M :=
  ⟨M.exact_vertices,M.exact_edges compact,M.exact_facets⟩

def Compatible.Rational {diag} (tri : Compatible Q diag T) :=
  ∀ i j, RationalPoint (tri.vertices i j)

/-- A potential result of the local construction. The bound on its length
    follows from the local accounting records. -/
structure Filling {diag} (tri : Compatible Q diag T) where
  pieces : Pieces K
  pairs : Pairing.Mates Q pieces.side
  rational : Q.Rational → tri.Rational → pieces.Rational
  run : CellCount.Run
  roots : run.T = T
  bases : run.F = F
  blocks : run.Output (List.ofFn pieces.combined.cell)

theorem Filling.finish {diag} {tri : Compatible Q diag T}
    (p : Filling tri) (d : Domain K) :
    ∃ M : Output Q, ExactBoundary Q M ∧
    (Q.Rational → tri.Rational → M.Rational) ∧
    M.H ≤ 734868*T+80276 ∧ M.H ≤ 815144*T := by
  obtain ⟨M,_,r,he⟩ := p.pieces.realize p.pairs
  have h := size_of_run M p.run (by rw [he]; exact p.blocks)
  rw [p.roots] at h
  exact ⟨M,M.exact d.compact,fun q t => r (p.rational q t),h⟩

/-- Open problem within this development. This step only needs one
    compatible triangulation, with no cardinality bound. -/
def Start : Prop :=
  ∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q,
    ∃ diag T, ∃ tri : Compatible Q diag T, Q.Rational → tri.Rational

/-- Open construction step, for an arbitrary compatible triangulation.
    The singular marking and distinct selected edges are already available. -/
def Construct : Prop :=
  ∀ {K : Set X} {F q T : ℕ}, Domain K → ∀ Q : Grid K F q, F % 2 = 0 →
    Marking Q → Q.Selection → ∀ {diag} (tri : Compatible Q diag T), Nonempty (Filling tri)

theorem on_triangulation (build : Construct) (d : Domain K) (Q : Grid K F q)
    (h : Conditions Q) {diag} (tri : Compatible Q diag T) :
    ∃ M : Output Q, ExactBoundary Q M ∧
    (Q.Rational → tri.Rational → M.Rational) ∧
    M.H ≤ 734868*T+80276 ∧ M.H ≤ 815144*T := by
  obtain ⟨even,⟨mark⟩⟩ := (conditions_iff_marks d Q).mp h
  obtain ⟨sel⟩ := Q.selection_exists
  obtain ⟨p⟩ := build d Q even mark sel tri
  exact p.finish d

theorem linear_of_construct (build : Construct) : LinearClaim := by
  refine ⟨815144,?_⟩
  intro K F q T d Q h diag ht
  obtain ⟨tri⟩ := ht
  obtain ⟨m,_,_,_,bound⟩ := on_triangulation build d Q h tri
  exact ⟨m,bound⟩

/-- A conditional reduction. Both arguments are still to be proved. -/
theorem reduce_to_construction (start : Start) (build : Construct) : TheoremOne := by
  apply remaining.mpr
  refine ⟨?_,?_,linear_of_construct build⟩
  · intro K F q d Q h
    obtain ⟨diag,T,tri,_⟩ := start d Q
    obtain ⟨m,_⟩ := on_triangulation build d Q h tri
    exact ⟨m⟩
  · intro K F q d Q h rat
    obtain ⟨diag,T,tri,htri⟩ := start d Q
    obtain ⟨m,_,r,_⟩ := on_triangulation build d Q h tri
    exact ⟨m,r rat (htri rat)⟩

#print axioms Pieces.combined
#print axioms Pieces.separate
#print axioms Pieces.produce
#print axioms Pieces.realize
#print axioms Output.exact
#print axioms Filling.finish
#print axioms on_triangulation
#print axioms linear_of_construct
#print axioms reduce_to_construction

end PolyHex.Prescribed
