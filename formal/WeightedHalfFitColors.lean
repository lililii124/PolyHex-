import WeightedHalfFitData

/-!
# Reordering the local vertices of a labelled tetrahedron

Six explicit permutations suffice, with no convention requiring a
particular label to be the majority label. Reversing the order of two
equal-label endpoints preserves the complete geometric prescription.
-/
namespace PolyHex.TileRule
open Set Cubical LocalSplit
open Prescribed (HexFilling RationalPoint)
noncomputable section

def order4 : Fin 6 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,1,3,2],![0,2,3,1],![1,2,3,0],![0,2,1,3],![0,3,1,2]]

theorem order4_bijective (r) : Function.Bijective (order4 r) := by
  have hi : Function.Injective (order4 r) := fun i j =>
    (by decide : ∀ r i j, order4 r i = order4 r j → i = j) r i j
  exact ⟨hi,Finite.surjective_of_injective hi⟩

def permutation (r) := Equiv.ofBijective (order4 r) (order4_bijective r)

theorem classify (c : Fin 4 → Bool) :
    ∃ e : Fin 4 ≃ Fin 4, ∃ d b : Bool,
    c ∘ e = ![d,d,d,b] ∨ c ∘ e = ![d,d,b,b] := by
  have test : ∀ i j k l : Bool, ∃ r : Fin 6,
      let t := ![i,j,k,l] ∘ order4 r
      t 0 = t 1 ∧ (t 2 = t 0 ∨ t 2 = t 3) := by decide
  have eq : ![c 0,c 1,c 2,c 3] = c := by funext i; fin_cases i <;> rfl
  have h := test (c 0) (c 1) (c 2) (c 3)
  rw [eq] at h
  obtain ⟨r,same,u|u⟩ := h
  · let t := c ∘ permutation r
    refine ⟨permutation r,t 0,t 3,Or.inl ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact same.symm
    · exact u
    · rfl
  · let t := c ∘ permutation r
    refine ⟨permutation r,t 0,t 3,Or.inr ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact same.symm
    · exact u
    · rfl

variable {K : Set X} {I : Type} {w : Weight} {L : HexFilling K I} {v : Tet} {c : Fin 4 → Bool}

theorem fits_ordered
    (test : ∀ i j k, i ≠ j → i ≠ k → j < k → c j = c k →
      (c i ≠ c j → Mixed w L (v i) (v j) (v k)) ∧
      (c i = c j → Mixed w L (center (v i) (v j) (v k)) (v j) (v k))) :
    Fits w L v c := by
  intro i j k ij ik jk same
  rcases lt_or_gt_of_ne jk with lt|gt
  · exact test i j k ij ik lt same
  · obtain ⟨s,d⟩ := test i k j ik ij gt same.symm
    refine ⟨fun neq => (s (fun e => neq (e.trans same.symm))).swap,?_⟩
    intro eq
    rw [center_swap]
    exact (d (eq.trans same)).swap

theorem fits_permute (e : Fin 4 ≃ Fin 4) :
    Fits w L (v ∘ e) (c ∘ e) ↔ Fits w L v c := by
  constructor
  · intro h i j k
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨k,rfl⟩ := e.surjective k
    intro ij ik jk
    exact h i j k (fun h => ij (congrArg e h)) (fun h => ik (congrArg e h))
      (fun h => jk (congrArg e h))
  · intro h i j k ij ik jk
    exact h (e i) (e j) (e k) (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)

theorem hull_permute (v : Tet) (e : Fin 4 ≃ Fin 4) : hull (v ∘ e) = hull v := by
  rw [hull,range_comp,e.surjective.range_eq,image_univ]
  rfl

def Fan (w : Weight) (L : HexFilling K I) (x y z : X) : Prop :=
  Mixed w L (center x y z) x y ∧ Mixed w L (center x y z) x z ∧ Mixed w L (center x y z) y z

variable {x y z : X}

theorem Fan.rotate (h : Fan w L x y z) : Fan w L y z x := by
  rw [Fan,← center_rotate x y z]
  exact ⟨h.2.2,h.1.swap,h.2.1.swap⟩

theorem Fan.at_first (h : Fan w L x y z) : Mixed w L (center x y z) y z := h.2.2

theorem Fan.at_second (h : Fan w L x y z) : Mixed w L (center y x z) x z := by
  rw [center_swap y x z,← center_rotate x y z]
  exact h.2.1

theorem Fan.at_third (h : Fan w L x y z) : Mixed w L (center z x y) x y := by
  rw [center_rotate]
  exact h.1

theorem fan_of_skin {t : Points}
    (h : FanSkin L t (centerOf t) (sides w t) (atCenter w t)) :
    Fan w L (t 0) (t 1) (t 2) := ⟨h 0,h 1,h 2⟩

#print axioms order4_bijective
#print axioms classify
#print axioms fits_ordered
#print axioms fits_permute
#print axioms hull_permute
#print axioms Fan.rotate
#print axioms Fan.at_first
#print axioms Fan.at_second
#print axioms Fan.at_third
#print axioms fan_of_skin
end
end PolyHex.TileRule
