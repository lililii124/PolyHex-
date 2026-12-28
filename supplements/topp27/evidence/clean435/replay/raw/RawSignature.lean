module
public import PolyHexPart043
public import PolyHexPart026
public import Mathlib.Analysis.Convex.Contractible
public import PolyHexPart052
@[expose] public section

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


/-! Test the input convention on the two bases discussed in the scope note. -/
open PolyHex.Prescribed

-- A reentrant corner at v₂ lies strictly inside the other three vertices.
example :
    ¬ StrictPlanar (![![0,0,0], ![2,0,0], ![1/2,1/2,0], ![0,2,0]] :
        Fin 4 → Fin 3 → ℝ) := by
  let v : Fin 4 → Fin 3 → ℝ := ![![0,0,0], ![2,0,0], ![1/2,1/2,0], ![0,2,0]]
  change ¬ StrictPlanar v
  intro hp
  obtain ⟨L,d,e₁,e₂,strict⟩ := hp.2 1
  change L (v 2) = d at e₂
  have h₀ := strict 0 (by decide) (by decide)
  have h₃ := strict 3 (by decide) (by decide)
  have rel : v 2 + v 2 + v 2 + v 2 = v 0 + v 0 + v 1 + v 3 := by
    funext i
    fin_cases i <;> norm_num [v]
  have eq := congrArg L rel
  simp only [map_add] at eq
  linarith only [h₀,h₃,e₁,e₂,eq]

-- v₁ is in the interior of the segment from v₀ to v₂.
example :
    ¬ StrictPlanar (![![0,0,0], ![1,0,0], ![2,0,0], ![0,1,0]] :
        Fin 4 → Fin 3 → ℝ) := by
  let v : Fin 4 → Fin 3 → ℝ := ![![0,0,0], ![1,0,0], ![2,0,0], ![0,1,0]]
  change ¬ StrictPlanar v
  intro hp
  obtain ⟨L,d,e₀,e₁,strict⟩ := hp.2 0
  change L (v 1) = d at e₁
  have h₂ := strict 2 (by decide) (by decide)
  have rel : v 1 + v 1 = v 0 + v 2 := by
    funext i
    fin_cases i <;> norm_num [v]
  have eq := congrArg L rel
  simp only [map_add] at eq
  linarith only [h₂,e₀,e₁,eq]
-- The obstruction survives simple connectedness. The first prism has a
-- nonconvex base. In the second, a marked point is not a corner of the base.
example :
    let P := fun a b c d : ℝ => {x : Fin 3 → ℝ |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
        (a * x 0 + b * x 1 ≤ 2 ∨ c * x 0 + d * x 1 ≤ 2)}
    let base := fun K : Set (Fin 3 → ℝ) => K ∩ {x | x 2 = 0}
    SimplyConnectedSpace (↥(P 1 3 3 1)) ∧ ¬ Convex ℝ (base (P 1 3 3 1)) ∧
      SimplyConnectedSpace (↥(P 1 2 1 2)) ∧
      (![1,0,0] : Fin 3 → ℝ) ∈ base (P 1 2 1 2) ∧
      (![1,0,0] : Fin 3 → ℝ) ∉ (base (P 1 2 1 2)).extremePoints ℝ := by
  intro P base
  have sc (a b c d : ℝ) : SimplyConnectedSpace (↥(P a b c d)) := by
    have ne : (P a b c d).Nonempty := ⟨0,by norm_num [P]⟩
    have star : StarConvex ℝ (0 : Fin 3 → ℝ) (P a b c d) := by
      intro x hx s t hs ht he
      obtain ⟨h₀,h₁,h₂,top,cut⟩ := hx
      simp only [P,Set.mem_ofPred_eq,smul_zero,zero_add,Pi.smul_apply,smul_eq_mul]
      have le : t ≤ 1 := by linarith only [hs,he]
      refine ⟨mul_nonneg ht h₀,mul_nonneg ht h₁,mul_nonneg ht h₂,?_,?_⟩
      · linarith only [le,mul_le_mul_of_nonneg_left top ht]
      · rcases cut with l | r
        · left
          linarith only [le,mul_le_mul_of_nonneg_left l ht]
        · right
          linarith only [le,mul_le_mul_of_nonneg_left r ht]
    let : ContractibleSpace (↥(P a b c d)) := star.contractibleSpace ne
    infer_instance
  refine ⟨sc _ _ _ _,?_,sc _ _ _ _,by norm_num [base,P],?_⟩
  · intro cv
    have h₁ : (![2,0,0] : Fin 3 → ℝ) ∈ base (P 1 3 3 1) := by norm_num [base,P]
    have h₂ : (![0,2,0] : Fin 3 → ℝ) ∈ base (P 1 3 3 1) := by norm_num [base,P]
    have h := cv h₁ h₂ (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    norm_num [base,P] at h
  · intro vertex
    have h₀ : (![0,0,0] : Fin 3 → ℝ) ∈ base (P 1 2 1 2) := by norm_num [base,P]
    have h₂ : (![2,0,0] : Fin 3 → ℝ) ∈ base (P 1 2 1 2) := by norm_num [base,P]
    have mid : (![1,0,0] : Fin 3 → ℝ) ∈ openSegment ℝ ![0,0,0] ![2,0,0] := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      funext i
      fin_cases i <;> norm_num
    have eq := ((mem_extremePoints.mp vertex).2 _ h₀ _ h₂ mid).1
    have bad := congrFun eq 0
    norm_num at bad


/-!
Three cross-version checks. The right sides record the two-ended
extremality predicates of Mathlib 4.14 and the standard path-space criterion.
-/
open Set
variable {A B : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ}

example : IsExtreme ℝ A B ↔
    B ⊆ A ∧ ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ A → ∀ ⦃z⦄, z ∈ B →
      z ∈ openSegment ℝ u v → u ∈ B ∧ v ∈ B := by
  constructor
  · intro h
    exact ⟨h.subset, fun _ hu _ hv _ hz e =>
      ⟨h.left_mem_of_mem_openSegment hu hv hz e, h.right_mem_of_mem_openSegment hu hv hz e⟩⟩
  · rintro ⟨sub, pair⟩
    exact ⟨sub, fun _ hu _ hv _ hz e => (pair hu hv hz e).1⟩

example : x ∈ A.extremePoints ℝ ↔
    x ∈ A ∧ ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ A →
      x ∈ openSegment ℝ u v → u = x ∧ v = x := by
  constructor
  · intro h
    exact ⟨h.1, fun u hu v hv e => (mem_extremePoints.mp h).2 u hu v hv e⟩
  · rintro ⟨hx, pair⟩
    exact ⟨hx, fun _ hu _ hv e => (pair hu hv e).1⟩

example {Y : Type*} [TopologicalSpace Y] :
    SimplyConnectedSpace Y ↔
      PathConnectedSpace Y ∧ ∀ a b : Y, Subsingleton (Path.Homotopic.Quotient a b) :=
  simply_connected_iff_paths_homotopic

#print axioms mem_extremePoints
#print axioms simply_connected_iff_paths_homotopic


/-! Extra 4.35 application tests for the inherited cycle group and simplex map. -/
namespace PolyHex.Singular.F2
open Set

example (K : Set (Fin 3 → ℝ)) :
    cycleAdd K = Submodule.addCommGroup (cycles K) := rfl

example {K : Set (Fin 3 → ℝ)} (σ : Triangle K) :
    (toSimplex σ).map = extend σ := rfl

example {K : Set (Fin 3 → ℝ)} (z : OneChain K) (h : boundary₁ z = 0) :
    homologyClass z h = 0 ↔ z ∈ LinearMap.range boundary₂ :=
  homologyClass_zero z h

#print axioms cycleAdd
#print axioms homologyClass_zero
end PolyHex.Singular.F2


namespace PolyHex.TileCert
example (ts : List Block) (i : Fin ts.length) : (slot ts i).val = ts.get i := rfl
#print axioms slot
#print axioms slot_onto
end PolyHex.TileCert

#print axioms PolyHex.Prescribed.Unnumbered.topp27_explicit_geometry
