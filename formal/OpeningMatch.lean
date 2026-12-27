import OpeningCharts
import FlagContact

/-!
# Comparing two charts on a marked interface

The simplex recovers the set of three target vertices. The marking
leaves two orders, which yield identical closed openings and identical
families of surrounding triangles. Only the weights at the three
vertices are used.
-/
namespace PolyHex.Prescribed.OpeningChart
open Cubical Set

/-- A marked triangle has exactly the two possible cyclic orders. -/
theorem marked_order {a b : Fin 3 → X}
    (ha : AffineIndependent ℝ a) (hb : AffineIndependent ℝ b)
    (h : Tri a = Tri b) (mark : a 0 = b 0) :
    a = b ∨ a = Aperture.swap b := by
  have vertices : range a = range b := by
    rw [← FlagContact.simplex_vertices ha,← FlagContact.simplex_vertices hb]
    exact congrArg (fun S : Set X => S.extremePoints ℝ) h
  obtain ⟨i,hi⟩ := vertices.subset (mem_range_self (f := a) 1)
  obtain ⟨j,hj⟩ := vertices.subset (mem_range_self (f := a) 2)
  have ni : i ≠ 0 := by
    rintro rfl
    exact ha.injective.ne (by decide : (0 : Fin 3) ≠ 1) (mark.trans hi)
  have nj : j ≠ 0 := by
    rintro rfl
    exact ha.injective.ne (by decide : (0 : Fin 3) ≠ 2) (mark.trans hj)
  have ne : i ≠ j := by
    rintro rfl
    exact ha.injective.ne (by decide : (1 : Fin 3) ≠ 2) (hi.symm.trans hj)
  have order : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by omega
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    funext k
    fin_cases k
    · exact mark
    · exact hi.symm
    · exact hj.symm
  · right
    funext k
    fin_cases k
    · exact mark
    · exact hi.symm
    · exact hj.symm

variable {S T : Set X} {x y : X} {u v : X → ℝ}
  (C : OpeningChart S x u) (D : OpeningChart T y v)

theorem target_order (hS : S = T) (hx : x = y) :
    C.target = D.target ∨ C.target = Aperture.swap D.target :=
  marked_order C.ind D.ind (C.hull.trans (hS.trans D.hull.symm))
    (C.mark.trans (hx.trans D.mark.symm))

theorem aligned_by (f : Fin 3 → Fin 3) (h : ∀ i, C.target i = D.target (f i))
    (w : ∀ i, u (C.target i) = v (C.target i)) :
    Aperture.Aligned C.e.toLinearMap D.e.toLinearMap C.ref (D.ref ∘ f) := by
  refine ⟨C.pos_ref,?_,?_⟩
  · intro i
    exact (C.denom i).trans ((w i).trans ((congrArg v (h i)).trans (D.denom _).symm))
  · intro i
    exact (C.send i).trans ((h i).trans (D.send _).symm)

theorem alignment (hS : S = T) (hx : x = y)
    (w : ∀ i, u (C.target i) = v (C.target i)) :
    Aperture.Aligned C.e.toLinearMap D.e.toLinearMap C.ref D.ref ∨
    Aperture.Aligned C.e.toLinearMap D.e.toLinearMap C.ref (Aperture.swap D.ref) := by
  rcases C.target_order D hS hx with eq|eq
  · exact Or.inl (C.aligned_by D id (congrFun eq) w)
  · exact Or.inr (C.aligned_by D (fun i => -i) (congrFun eq) w)

/-- The correspondence also records the numbering of all corners
    and of the surrounding triangles in either orientation. -/
theorem ordered_match (hS : S = T) (hx : x = y)
    (w : ∀ i, u (C.target i) = v (C.target i)) :
    (C.corner = D.corner ∧ C.ring = D.ring) ∨
    ((∀ j, C.corner j = D.corner (-j)) ∧
      ∀ k, C.ring k = D.ring (Aperture.ringFlip k)) := by
  rcases C.alignment D hS hx w with h|h
  · exact Or.inl ⟨funext h.corners,funext h.ring_eq⟩
  · exact Or.inr ⟨h.corners_swap,h.ring_swap⟩

theorem matches_at (hS : S = T) (hx : x = y)
    (w : ∀ i, u (C.target i) = v (C.target i)) :
    C.cap = D.cap ∧ range C.ring = range D.ring := by
  rcases C.alignment D hS hx w with h|h
  · exact ⟨h.cap_eq,h.rings_eq⟩
  · exact ⟨h.cap_swap,h.rings_swap⟩

theorem same_opening (hS : S = T) (hx : x = y) (hu : u = v) :
    C.cap = D.cap ∧ range C.ring = range D.ring :=
  C.matches_at D hS hx (fun i => congrFun hu (C.target i))

#print axioms marked_order
#print axioms target_order
#print axioms aligned_by
#print axioms alignment
#print axioms ordered_match
#print axioms matches_at
#print axioms same_opening

end PolyHex.Prescribed.OpeningChart
