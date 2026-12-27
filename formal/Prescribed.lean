import SingularNecessity
import CubicalAssembly
import Matching
import Oriented
import FromSingular
import Mathlib.Topology.Homeomorph
import Mathlib.Analysis.Convex.Topology

/-!
Concrete hypotheses and conclusion of PolyHex, Theorem 1.
An output is an indexed mesh in real three-space with *all six* facets of
each cell recorded. There are no conditions on a global coloring of its
vertices and the two parity conditions are not part of an output.
-/
namespace PolyHex.Prescribed
open Cubical Set Necessity

/-- A topological three-manifold with boundary, specified by relative charts.
    The closed half-space includes the interior charts as a special case. -/
def HalfSpace : Set X := {x | 0 ≤ x 2}

def Manifold (K : Set X) : Prop :=
  ∀ x ∈ K, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
    Nonempty (↥(U ∩ K) ≃ₜ ↥(V ∩ HalfSpace))

/-- The open diagonals intersect. Together with extremality and
    injectivity this excludes nonplanar, concave and flat quadrangles. -/
structure Quad where
  v : Fin 4 → X
  inj : Function.Injective v
  diagonals : (openSegment ℝ (v 0) (v 2) ∩ openSegment ℝ (v 1) (v 3)).Nonempty
  corners : ∀ i, v i ∈ (convexHull ℝ (range v)).extremePoints ℝ
  sides : ∀ i, IsExtreme ℝ (convexHull ℝ (range v)) (segment ℝ (v i) (v (i+1)))

def Quad.body (g : Quad) := convexHull ℝ (range g.v)

variable {K : Set X} {F q : ℕ}

/-- Indices of the original edges are shared across all boundary components.
    Their orientations can be chosen arbitrarily. -/
structure Grid (K : Set X) (F q : ℕ) where
  quad : Fin F → Quad
  edges : Fin q → X × X
  face_edge : Fin F → Fin 4 → Fin q
  distinct : ∀ a, Function.Injective (face_edge a)
  twice : Matching.ExactlyTwoFaces face_edge
  ends : ∀ f j, TriangleSystem.Joins (edges (face_edge f j))
    ((quad f).v j) ((quad f).v (j+1))
  different : Function.Injective (fun j => segment ℝ (edges j).1 (edges j).2)
  unique : Function.Injective (fun f => (quad f).body)
  meet : ∀ f g, IsExtreme ℝ (quad f).body ((quad f).body ∩ (quad g).body)
  skin : ∀ x, x ∈ frontier K ↔ ∃ i, x ∈ (quad i).body

structure Domain (K : Set X) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  solid : closure (interior K) = K
  manifold : Manifold K

def ProperFace (C S : Set X) : Prop :=
  S.Nonempty ∧ S ≠ C ∧ Convex ℝ S ∧ IsExtreme ℝ C S

def Facet (C S : Set X) : Prop :=
  ProperFace C S ∧ ∀ T, ProperFace C T → S ⊆ T → S = T

/-- The slot table names the actual maximal proper faces, with two
    occurrences internally and one on the specified exterior. -/
structure Output (Q : Grid K F q) where
  H : ℕ
  I : ℕ
  mesh : Mesh K (Fin H)
  full : ∀ i, (interior (mesh.cell i).body).Nonempty
  separate : Function.Injective (fun i => (mesh.cell i).body)
  inc : FacetIncidences H I F
  face : Fin (I+F) → Quad
  ids : Function.Injective (fun j => (face j).body)
  slots : ∀ i, Function.Injective (inc.slot i)
  listed : ∀ i S, Facet (mesh.cell i).body S ↔ ∃ r, (face (inc.slot i r)).body = S
  boundary : ∀ f, (face (Fin.natAdd I f)).body = (Q.quad f).body

def RationalPoint (x : X) : Prop := ∀ i, ∃ r : ℚ, (r : ℝ) = x i

def Grid.Rational (Q : Grid K F q) : Prop := ∀ i u, RationalPoint ((Q.quad i).v u)
def Output.Rational {Q : Grid K F q} (M : Output Q) : Prop :=
  ∀ i u, RationalPoint ((M.mesh.cell i).corner u)

/-- The integer-valued count formulation uses the actual directed paths
    on the parameter interval. No mod-two cochain is part of the input. -/
def NullBoundary (Q : Grid K F q) (v : Fin q → Bool) : Prop :=
  ∃ chain : List (Singular.Simplex K), ∀ a : Singular.Path,
    (Singular.directedSides chain).countP (Singular.pathIndicator a) % 2 =
    (Singular.selectedPaths Q.edges v).countP (Singular.pathIndicator a) % 2

def Conditions (Q : Grid K F q) : Prop :=
  F % 2 = 0 ∧ ∀ v, NullBoundary Q v → Boundary.parity v = false

namespace Grid
variable (Q : Grid K F q)

theorem side (j : Fin q) : ∃ f, (Q.edges j).1 ≠ (Q.edges j).2 ∧
    IsExtreme ℝ (Q.quad f).body (segment ℝ (Q.edges j).1 (Q.edges j).2) := by
  obtain ⟨f,g,_,use⟩ := Q.twice j
  obtain ⟨k,hk⟩ := (use f).mpr (Or.inl rfl)
  have hne : (Q.quad f).v k ≠ (Q.quad f).v (k+1) :=
    fun e => (by decide : ∀ i : Fin 4, i ≠ i+1) k ((Q.quad f).inj e)
  have h := Q.ends f k
  rw [hk] at h
  refine ⟨f,?_⟩
  rcases h with h|h
  · rw [h]
    exact ⟨hne,(Q.quad f).sides k⟩
  · rw [h,segment_symm]
    exact ⟨hne.symm,(Q.quad f).sides k⟩

theorem segments (hc : IsClosed K) (j : Fin q) :
    Set.MapsTo (Singular.line (Q.edges j).1 (Q.edges j).2) (Icc 0 1) K := by
  obtain ⟨f,_,ex⟩ := Q.side j
  intro t ht
  have here : Singular.line (Q.edges j).1 (Q.edges j).2 t ∈
      segment ℝ (Q.edges j).1 (Q.edges j).2 :=
    ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩
  exact hc.frontier_subset ((Q.skin _).mpr ⟨f,ex.1 here⟩)

theorem translation (hc : IsClosed K) :
    Conditions Q ↔ F % 2 = 0 ∧ Singular.EvenBoundaries K Q.edges := by
  have eq (v) : Singular.Bounds K Q.edges v ↔ NullBoundary Q v :=
    Singular.bounds_iff_counts _ _ _ (Q.segments hc)
  exact and_congr_right fun _ =>
    ⟨fun h v hv => h v ((eq v).mp hv),fun h v hv => h v ((eq v).mpr hv)⟩

theorem matching : ∃ choice : Fin F → Fin 4, Function.Injective
    (fun i => Q.face_edge i (choice i)) := by
  obtain ⟨a,ha⟩ := Matching.quadrangulation_matching Q.face_edge
    (fun f _ _ h => Q.distinct f h) Q.twice
  exact ⟨a,fun _ _ e => ha _ _ e⟩

end Grid

private theorem point_off {n : ℕ} : ∀ i j : Fin n, i ≠ j → Boundary.point i j = false := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i j
    refine index_cases ?_ ?_ i
    · refine index_cases ?_ ?_ j
      · exact fun h => (h rfl).elim
      · exact fun _ _ => rfl
    · intro a
      refine index_cases ?_ ?_ j
      · exact fun _ => rfl
      · exact fun b h => ih a b (fun he => h (congrArg Fin.succ he))

theorem named_facet {H I : ℕ} (inc : FacetIncidences H I F) (j : Fin (I+F)) :
    ∃ i k, inc.slot i k = j := by
  by_contra hn
  have zero (i : Fin H) : countSum (fun k => hit (inc.slot i k) j) = 0 := by
    refine (count_congr _ _ ?_).trans (count_zero 6)
    intro k
    rw [hit,point_off _ _ (fun e => hn ⟨i,k,e⟩)]
    rfl
  have none : occurrences inc.slot j = 0 :=
    (count_congr _ _ zero).trans (count_zero H)
  rw [inc.counts] at none
  split at none <;> contradiction

namespace Output
variable {Q : Grid K F q} (M : Output Q)

theorem boundary_face (f : Fin F) : ∃ i, Facet (M.mesh.cell i).body (Q.quad f).body := by
  obtain ⟨i,k,hk⟩ := named_facet M.inc (Fin.natAdd M.I f)
  exact ⟨i,(M.listed i _).mpr ⟨k,by rw [hk,M.boundary]⟩⟩

/-- Original edges are recovered from the geometry of the prescribed
    facets. Their occurrence is not an additional input hypothesis. -/
theorem original_edges (j : Fin q) : M.mesh.Edge (Q.edges j).1 (Q.edges j).2 := by
  obtain ⟨f,ne,ex⟩ := Q.side j
  obtain ⟨i,h⟩ := M.boundary_face f
  exact ⟨i,(edge_iff _ _ _).mpr ⟨ne,h.1.2.2.2.trans ex⟩⟩

theorem intact (j : Fin q) {z : X}
    (hz : z ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2) (i : Fin M.H) :
    z ∉ range (M.mesh.cell i).corner := by
  obtain ⟨k,h⟩ := M.original_edges j
  exact M.mesh.no_edge_split (i:=k) h hz i

include M in
theorem necessary (hc : IsCompact K) : Conditions Q :=
  (Q.translation hc.isClosed).mpr (Singular.necessary M.mesh hc M.inc Q.edges M.original_edges)

end Output

/-- Necessity direction of Theorem 1 in the real model. -/
theorem necessity (d : Domain K) (Q : Grid K F q) :
    Nonempty (Output Q) → Conditions Q := fun ⟨M⟩ => M.necessary d.compact

#print axioms Grid.side
#print axioms Grid.segments
#print axioms Grid.translation
#print axioms Grid.matching
#print axioms named_facet
#print axioms Output.boundary_face
#print axioms Output.original_edges
#print axioms Output.intact
#print axioms necessity

end PolyHex.Prescribed
