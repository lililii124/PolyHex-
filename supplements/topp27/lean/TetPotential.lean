import EvenBoundary
import ToppPrimal

namespace PolyHex.Topp
open Cubical Set Prescribed
variable {K : Set X} {n : ℕ}

noncomputable def asCover {F q : ℕ} {Q : Grid K F q} {δ : Fin F → Bool}
    (t : Compatible Q δ n) : TetCover n K :=
  ⟨t.vertices,t.independent,t.contact,t.nodup,by ext x; rw [mem_iUnion,t.cover]⟩

variable (C : TetCover n K)

theorem contains (x : X) : x ∈ K ↔ ∃ i, x ∈ Tet (C.v i) := by
  rw [← mem_iUnion, C.cover]

theorem commonVertex (x : X) (hx : x ∈ K) :
    ∃ v, ∀ i, x ∈ Tet (C.v i) → v ∈ range (C.v i) := by
  obtain ⟨i,hi⟩ := (contains C x).mp hx
  let A : Set X := {y | ∀ j, x ∈ Tet (C.v j) → y ∈ Tet (C.v j)}
  have he : IsExtreme ℝ (Tet (C.v i)) A := by
    refine ⟨fun _ hy => hy i hi, ?_⟩
    intro a ha b hb z hz seg
    have aux (j) (hj : x ∈ Tet (C.v j)) :=
      (C.meet i j).2 ha hb ⟨hz i hi,hz j hj⟩ seg
    exact ⟨fun j hj => (aux j hj).1.2,fun j hj => (aux j hj).2.2⟩
  have cv : Convex ℝ A := by
    intro u hu v hv a b ha hb sum j hj
    exact (convex_convexHull ℝ _) (hu j hj) (hv j hj) ha hb sum
  have hit : (range (C.v i) ∩ A).Nonempty := by
    by_contra emp
    have h : x ∈ A := fun _ hj => hj
    rw [PyramidFaces.generated_by_vertices cv he,not_nonempty_iff_eq_empty.mp emp,
      convexHull_empty] at h
    exact h
  obtain ⟨u,hu,h⟩ := hit
  exact ⟨u,fun j hj => C.vertex_transfer hu (h j hj)⟩

theorem selector :
    ∃ σ : X → X, (∀ i x, x ∈ Tet (C.v i) → σ x ∈ range (C.v i)) ∧
      ∀ i x, x ∈ range (C.v i) → σ x = x := by
  classical
  have p (x : X) : ∃ v, (∀ i, x ∈ Tet (C.v i) → v ∈ range (C.v i)) ∧
      ∀ i, x ∈ range (C.v i) → v = x := by
    by_cases hv : ∃ i, x ∈ range (C.v i)
    · obtain ⟨i,hi⟩ := hv
      exact ⟨x,fun _ h => C.vertex_transfer hi h,fun _ _ => rfl⟩
    by_cases hx : x ∈ K
    · obtain ⟨u,hu⟩ := commonVertex C x hx
      exact ⟨u,hu,fun i h => (hv ⟨i,h⟩).elim⟩
    exact ⟨x,fun i h => (hx ((contains C x).mpr ⟨i,h⟩)).elim,fun _ _ => rfl⟩
  choose σ hs using p
  exact ⟨σ,fun i x => (hs x).1 i,fun i x => (hs x).2 i⟩

/-- Exactly the triangle equations, including repeated endpoints. -/
def ClosedOnTets (ω : X → X → F2) : Prop :=
  ∀ i, ∀ a ∈ range (C.v i), ∀ x ∈ range (C.v i), ∀ y ∈ range (C.v i),
    ω a y - ω a x = ω x y

theorem integrateTets (sc : SimplyConnectedSpace (↥K))
    (ω : X → X → F2) (h : ClosedOnTets C ω) :
    ∃ f : X → F2, ∀ i, ∀ x ∈ range (C.v i), ∀ y ∈ range (C.v i),
      f y - f x = ω x y := by
  obtain ⟨σ,hs,fix⟩ := selector C
  let A (i : Fin n) := Tet (C.v i)
  let p (i : Fin n) (x : X) := ω (C.v i 0) (σ x)
  have cl (i) : IsClosed (A i) := (finite_range _).isCompact_convexHull.isClosed
  have diff (i) (x y : X) (hx : x ∈ A i) (hy : y ∈ A i) :
      p i y - p i x = ω (σ x) (σ y) :=
    h i _ (mem_range_self 0) _ (hs i x hx) _ (hs i y hy)
  obtain ⟨f,hf⟩ := primal A p sc cl (fun _ => convex_convexHull ℝ _) (contains C)
    (fun i j x y a b => (diff i x y a.1 b.1).trans (diff j x y a.2 b.2).symm)
  refine ⟨f,fun i x hx y hy => ?_⟩
  have a := C.inside_vertex hx
  have b := C.inside_vertex hy
  rw [hf i x y a b, diff i x y a b, fix i x hx, fix i y hy]

#print axioms commonVertex
#print axioms selector
#print axioms integrateTets
end PolyHex.Topp
