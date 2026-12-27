import Frame
import StellarMap
import Marks

/-!
# Matching a marked triangular opening in two projective charts

The first source vertex is marked. Reversing the order of the other
two reverses the four corners and permutes the seven surrounding
triangles. All statements about images refer to closed convex hulls.
-/

namespace PolyHex.Aperture
noncomputable section
open Set Projection
open RealWeights (lift lift_last lift_coord project)
open StellarMap (evaluate evaluate_apply)

def coeff : Fin 4 → Fin 3 → ℝ :=
  ![![4/9,5/18,5/18], ![1/3,5/12,1/4], ![2/9,7/18,7/18], ![1/3,1/4,5/12]]

def corner (t : Fin 3 → X) (j : Fin 4) : X := evaluate t (coeff j)

def cap (t : Fin 3 → X) : Set X := convexHull ℝ (range (corner t))

def swap (t : Fin 3 → X) (i : Fin 3) := t (-i)

theorem coeff_pos (j : Fin 4) (i : Fin 3) : 0 < coeff j i := by
  fin_cases j <;> fin_cases i <;> norm_num [coeff]

theorem coeff_sum (j : Fin 4) : ∑ i, coeff j i = 1 := by
  fin_cases j <;> norm_num [coeff,Fin.sum_univ_three]

theorem formula (t : Fin 3 → X) :
    let o := (1/3 : ℝ) • (t 0 + t 1 + t 2)
    let u := (1/6 : ℝ) • (t 0 - o)
    let v := (1/12 : ℝ) • (t 1 - t 2)
    corner t = ![o+u,o+v,o-u,o-v] := by
  dsimp only
  funext j i
  fin_cases j <;>
    simp [corner,evaluate_apply,Fin.sum_univ_three,coeff,smul_eq_mul] <;> ring

theorem corner_mem (t : Fin 3 → X) (j : Fin 4) :
    corner t j ∈ convexHull ℝ (range t) := by
  rw [← StellarMap.eval_simplex]
  exact ⟨_,⟨fun i => (coeff_pos j i).le,coeff_sum j⟩,rfl⟩

theorem corner_swap (t : Fin 3 → X) (j : Fin 4) :
    corner (swap t) j = corner t (-j) := by
  have h (i : Fin 3) : coeff j i = coeff (-j) (-i) := by
    fin_cases j <;> fin_cases i <;> rfl
  rw [corner,corner,evaluate_apply,evaluate_apply,Fin.sum_univ_three,Fin.sum_univ_three,
    h 0,h 1,h 2,add_assoc,add_assoc,add_comm (coeff (-j) (-1) • swap t 1)]
  rfl

theorem reverse_mark (j : Fin 4) : Marks.reverseCorner j = -j := by fin_cases j <;> rfl

theorem cap_reverse (t : Fin 3 → X) : cap (swap t) = cap t := by
  unfold cap
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨-j,(corner_swap t j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨-j,by rw [corner_swap,neg_neg]⟩

/-- The ordered triples are abq, bcr, cas, aqp, aps, brq, csr. -/
def table : Fin 7 → Fin 3 → Fin 3 ⊕ Fin 4 :=
  ![![.inl 0,.inl 1,.inr 1], ![.inl 1,.inl 2,.inr 2], ![.inl 2,.inl 0,.inr 3],
    ![.inl 0,.inr 1,.inr 0], ![.inl 0,.inr 0,.inr 3],
    ![.inl 1,.inr 2,.inr 1], ![.inl 2,.inr 3,.inr 2]]

def triples {α : Type*} (t : Fin 3 → α) (d : Fin 4 → α) (k : Fin 7) (i : Fin 3) :=
  Sum.elim t d (table k i)

def ringPoints (t : Fin 3 → X) := triples t (corner t)

def ring (t : Fin 3 → X) (k : Fin 7) := convexHull ℝ (range (ringPoints t k))

def ringFlip : Fin 7 → Fin 7 := ![2,1,0,4,3,6,5]

def orderFlip (k : Fin 7) : Fin 3 → Fin 3 :=
  if k.val < 3 then ![1,0,2] else ![0,2,1]

theorem ring_involution : Function.Involutive ringFlip := by
  intro i
  fin_cases i <;> rfl

theorem ring_order (t : Fin 3 → X) (k : Fin 7) (i : Fin 3) :
    ringPoints (swap t) k i = ringPoints t (ringFlip k) (orderFlip k i) := by
  have perm : ∀ (l : Fin 7) (a : Fin 3),
      table (ringFlip l) (orderFlip l a) =
        Sum.map Neg.neg Neg.neg (table l a) := by decide
  unfold ringPoints triples
  rw [perm]
  cases table k i with
  | inl j => rfl
  | inr j => exact corner_swap t j

theorem ring_reverse (t : Fin 3 → X) (k : Fin 7) :
    ring (swap t) k = ring t (ringFlip k) := by
  have inv : Function.Involutive (orderFlip k) := by
    intro i
    unfold orderFlip
    split <;> fin_cases i <;> rfl
  unfold ring
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,(ring_order t k i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨orderFlip k i,by rw [ring_order,inv i]⟩

theorem ring_source (t : Fin 3 → X) (k : Fin 7) (i : Fin 3) :
    ringPoints t k i ∈ range t ∪ range (corner t) := by
  unfold ringPoints triples
  cases table k i with
  | inl j => exact Or.inl (mem_range_self j)
  | inr j => exact Or.inr (mem_range_self j)

#print axioms coeff_pos
#print axioms coeff_sum
#print axioms formula
#print axioms corner_mem
#print axioms corner_swap
#print axioms reverse_mark
#print axioms cap_reverse
#print axioms ring_involution
#print axioms ring_order
#print axioms ring_reverse
#print axioms ring_source

/-- An affine combination lifts to the same combination of lifted vertices. -/
theorem lift_eval (t : Fin 3 → X) {b : Fin 3 → ℝ} (mass : ∑ i, b i = 1) :
    lift (evaluate t b) = ∑ i, b i • lift (t i) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change lift _ 3 = (∑ i, b i • lift (t i)) 3
    simp only [lift_last, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_one,mass]
  · simp only [evaluate_apply,lift_coord,Finset.sum_apply,Pi.smul_apply]

/-- Both charts give identical affine vertices and positive homogeneous
    denominators on the three matched vertices. -/
structure Aligned (M N : Hom) (t u : Fin 3 → X) : Prop where
  pos : ∀ i, 0 < D M (t i)
  denom : ∀ i, D M (t i) = D N (u i)
  image : ∀ i, F M (t i) = F N (u i)

namespace Aligned
variable {M N : Hom} {t u : Fin 3 → X}

theorem of_realizes {I J : Type*} {x y : I → X} {p q : J → X}
    {w : I → ℝ} {v : J → ℝ}
    (m : Frame.Realizes M x y w) (n : Frame.Realizes N p q v)
    (a : Fin 3 → I) (b : Fin 3 → J)
    (target : ∀ i, y (a i) = q (b i)) (weights : ∀ i, w (a i) = v (b i)) :
    Aligned M N (x ∘ a) (p ∘ b) := by
  constructor
  · intro i
    rw [Function.comp_apply,m.denominators]
    exact m.weights _
  · intro i
    rw [Function.comp_apply,Function.comp_apply,m.denominators,n.denominators,weights]
  · intro i
    rw [Function.comp_apply,Function.comp_apply,m.vertices,n.vertices,target]

variable (h : Aligned M N t u)
include h

theorem symm : Aligned N M u t :=
  ⟨fun i => (h.denom i) ▸ h.pos i,fun i => (h.denom i).symm,fun i => (h.image i).symm⟩

theorem homogeneous (i : Fin 3) : M (lift (t i)) = N (lift (u i)) := by
  rw [RealWeights.vertex_image M (h.pos i) (h.image i),
    RealWeights.vertex_image N (h.symm.pos i) (rfl : F N (u i) = F N (u i))]
  exact congrArg (fun a : ℝ => a • lift (F N (u i))) (h.denom i)

theorem affine {b : Fin 3 → ℝ} (mass : ∑ i, b i = 1) :
    M (lift (evaluate t b)) = N (lift (evaluate u b)) := by
  rw [lift_eval _ mass,lift_eval _ mass,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,map_smul,h.homogeneous])

theorem corners (j : Fin 4) : F M (corner t j) = F N (corner u j) :=
  congrArg project (h.affine (coeff_sum j))

theorem corner_den (j : Fin 4) : D M (corner t j) = D N (corner u j) :=
  congrFun (h.affine (coeff_sum j)) 3

theorem triangle_pos : PositiveOn M (convexHull ℝ (range t)) := by
  apply positive_convexHull
  rintro _ ⟨i,rfl⟩
  exact h.pos i

theorem corner_pos : PositiveOn M (range (corner t)) := by
  rintro _ ⟨j,rfl⟩
  exact h.triangle_pos (corner_mem t j)

theorem cap_eq : F M '' cap t = F N '' cap u := by
  rw [cap,cap,image_convexHull h.corner_pos,image_convexHull h.symm.corner_pos,
    ← range_comp,← range_comp,show F M ∘ corner t = F N ∘ corner u from funext h.corners]

theorem ring_pos (k : Fin 7) : PositiveOn M (range (ringPoints t k)) := by
  rintro _ ⟨i,rfl⟩
  rcases ring_source t k i with ⟨a,ea⟩|hit
  · exact ea ▸ h.pos a
  · exact h.corner_pos hit

theorem ring_points (k : Fin 7) : F M ∘ ringPoints t k = F N ∘ ringPoints u k := by
  have map (L : Hom) (s : Fin 3 → X) :
      F L ∘ ringPoints s k = triples (F L ∘ s) (F L ∘ corner s) k := by
    funext i
    simp only [ringPoints,triples,Function.comp_apply]
    cases table k i <;> rfl
  rw [map,map,show F M ∘ t = F N ∘ u from funext h.image,
    show F M ∘ corner t = F N ∘ corner u from funext h.corners]

theorem ring_eq (k : Fin 7) : F M '' ring t k = F N '' ring u k := by
  rw [ring,ring,image_convexHull (h.ring_pos k),image_convexHull (h.symm.ring_pos k),
    ← range_comp,← range_comp,h.ring_points]

theorem rings_eq : range (fun k => F M '' ring t k) = range (fun k => F N '' ring u k) :=
  congrArg range (funext h.ring_eq)

omit h
variable (rev : Aligned M N t (swap u))
include rev

theorem corners_swap (j : Fin 4) : F M (corner t j) = F N (corner u (-j)) := by
  rw [rev.corners,corner_swap]

theorem cap_swap : F M '' cap t = F N '' cap u := by
  rw [rev.cap_eq,cap_reverse]

theorem ring_swap (k : Fin 7) : F M '' ring t k = F N '' ring u (ringFlip k) := by
  rw [rev.ring_eq,ring_reverse]

theorem rings_swap : range (fun k => F M '' ring t k) = range (fun k => F N '' ring u k) := by
  ext S
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨ringFlip k,(rev.ring_swap k).symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨ringFlip k,by simpa only [ring_involution k] using rev.ring_swap (ringFlip k)⟩

end Aligned

#print axioms Aligned.rings_eq
#print axioms Aligned.rings_swap
#print axioms lift_eval
#print axioms Aligned.of_realizes
#print axioms Aligned.symm
#print axioms Aligned.homogeneous
#print axioms Aligned.affine
#print axioms Aligned.corners
#print axioms Aligned.corner_den
#print axioms Aligned.triangle_pos
#print axioms Aligned.corner_pos
#print axioms Aligned.cap_eq
#print axioms Aligned.ring_pos
#print axioms Aligned.ring_points
#print axioms Aligned.ring_eq
#print axioms Aligned.corners_swap
#print axioms Aligned.cap_swap
#print axioms Aligned.ring_swap

end
end PolyHex.Aperture
