import TOPP27Geometry

/-!
This external application uses no PolyHex constant in the statement.
In particular, every input is data or a predicate in Mathlib. Abbreviations in
the conclusion are local let-expressions. One direction reconstructs a mesh
from its geometric properties. The other uses the simultaneous theorem.
-/
open Set

example
    {K : Set (Fin 3 → ℝ)} {B : Finset (Fin 4 → Fin 3 → ℝ)}
    (compact : IsCompact K)
    (connected : IsConnected K)
    (solid : closure (interior K) = K)
    (manifold : ∀ x ∈ K, ∃ U V : Set (Fin 3 → ℝ), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
      Nonempty (↥(U ∩ K) ≃ₜ ↥(V ∩ {p | 0 ≤ p 2})))
    (strict : ∀ v ∈ B,
      (∃ n : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, n ≠ 0 ∧ ∀ i, n (v i) = n (v 0)) ∧
      ∀ i, ∃ (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (d : ℝ),
        L (v i) = d ∧ L (v (i+1)) = d ∧
        ∀ j, j ≠ i → j ≠ i+1 → d < L (v j))
    (meet : ∀ v ∈ B, ∀ w ∈ B, v ≠ w →
      let S := convexHull ℝ (range v) ∩ convexHull ℝ (range w)
      S = ∅ ∨ (∃ i, S = {v i}) ∨ ∃ i, S = segment ℝ (v i) (v (i+1)))
    (twice : ∀ E, (∃ v ∈ B, ∃ i, segment ℝ (v i) (v (i+1)) = E) →
      ∃ v ∈ B, ∃ w ∈ B, v ≠ w ∧ ∀ u ∈ B,
        (∃ i, segment ℝ (u i) (u (i+1)) = E) ↔ u = v ∨ u = w)
    (skin : ∀ x, x ∈ frontier K ↔ ∃ v ∈ B, x ∈ convexHull ℝ (range v))
    (sc : SimplyConnectedSpace (↥K)) :
    let faces := fun A : Set (Fin 3 → ℝ) =>
      {S : Set (Fin 3 → ℝ) // Convex ℝ S ∧ IsExtreme ℝ A S}
    let proper := fun A S : Set (Fin 3 → ℝ) =>
      S.Nonempty ∧ S ≠ A ∧ Convex ℝ S ∧ IsExtreme ℝ A S
    let facet := fun A S : Set (Fin 3 → ℝ) =>
      proper A S ∧ ∀ T, proper A T → S ⊆ T → S = T
    (∃ C : Finset (Set (Fin 3 → ℝ)),
      (K = ⋃ A ∈ C, A) ∧
      (∀ A ∈ C, IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty ∧
        Nonempty (faces A ≃o faces (Icc (0 : Fin 3 → ℝ) 1))) ∧
      (∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint (interior A) D) ∧
      (∀ A ∈ C, ∀ D ∈ C, IsClosed (A ∩ D) ∧ Convex ℝ (A ∩ D) ∧
        IsExtreme ℝ A (A ∩ D) ∧ IsExtreme ℝ D (A ∩ D)) ∧
      (∀ A ∈ C, ∀ S, facet A S → ∃ v : Fin 4 → Fin 3 → ℝ,
        ((∃ n : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, n ≠ 0 ∧ ∀ i, n (v i) = n (v 0)) ∧
         ∀ i, ∃ (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (d : ℝ),
           L (v i) = d ∧ L (v (i+1)) = d ∧
           ∀ j, j ≠ i → j ≠ i+1 → d < L (v j)) ∧ S = convexHull ℝ (range v)) ∧
      (∀ S, ((∃ A ∈ C, facet A S) ∧ S ⊆ frontier K) ↔
        ∃ v ∈ B, S = convexHull ℝ (range v)) ∧
      (∀ x y, ((x ≠ y ∧ ∃ A ∈ C, IsExtreme ℝ A (segment ℝ x y)) ∧
        segment ℝ x y ⊆ frontier K) ↔
        ∃ v ∈ B, ∃ i, ({x,y} : Set (Fin 3 → ℝ)) = {v i,v (i+1)}) ∧
      (∀ x, (x ∈ frontier K ∧ ∃ A ∈ C, x ∈ A.extremePoints ℝ) ↔ ∃ v ∈ B, x ∈ range v) ∧
      (∀ x y z, (∃ v ∈ B, ∃ i, ({x,y} : Set (Fin 3 → ℝ)) = {v i,v (i+1)}) →
        z ∈ openSegment ℝ x y → ∀ A ∈ C, z ∉ A.extremePoints ℝ)) ↔ B.card % 2 = 0 := by
  have d : PolyHex.Prescribed.Domain K := ⟨compact, connected, solid, manifold⟩
  have s : PolyHex.Prescribed.Unnumbered.Surface K B := ⟨strict, meet, twice, skin⟩
  constructor
  · rintro ⟨C,cover,cells,_,common,_,boundary,_⟩
    apply (PolyHex.Prescribed.Unnumbered.topp27 d s sc).mp
    refine ⟨C, fun A h => (cells A h).1, fun A h => (cells A h).2.1,
      fun A h => (cells A h).2.2.2, ?_, fun A h D g => (common A h D g).2.2.1, boundary⟩
    intro x
    rw [cover]
    simp only [Set.mem_iUnion, exists_prop]
  intro even
  obtain ⟨C, cover, cells, disjoint, common, planar, boundary, edges, vertices, intact, _⟩ :=
    (PolyHex.Prescribed.Unnumbered.topp27_explicit_geometry d s sc).mpr even
  refine ⟨C,cover,cells,disjoint,?_,planar,boundary,edges,vertices,intact⟩
  intro A ha D hd
  obtain ⟨left,right⟩ := common A ha D hd
  exact ⟨left.closed,left.convex,left.extreme,right.extreme⟩
