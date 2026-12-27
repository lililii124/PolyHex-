import IncidentQuad

/-!
# Temporary midpoint on a prescribed diagonal

Every point strictly between the opposite corners forces the entire
quadrilateral in any convex extreme subset that contains it. In particular
the midpoint belongs to just the two halves of its own quadrilateral.
-/
namespace PolyHex.Prescribed.Grid
open Cubical Set

variable {K : Set X} {F q : ℕ} (Q : Grid K F q) (diag : Fin F → Bool)

def diagStart (d : Bool) : Fin 4 := if d then 1 else 0

noncomputable def diagPoint (f : Fin F) : X :=
  (1/2 : ℝ) • (Q.quad f).v (diagStart (diag f)) +
    (1/2 : ℝ) • (Q.quad f).v (diagStart (diag f)+2)

theorem diag_open (f : Fin F) :
    Q.diagPoint diag f ∈ openSegment ℝ ((Q.quad f).v (diagStart (diag f)))
      ((Q.quad f).v (diagStart (diag f)+2)) :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩

theorem diag_mem (f : Fin F) :
    Q.diagPoint diag f ∈ baseDiagonal (Q.quad f) (diag f) :=
  openSegment_subset_segment ℝ _ _ (Q.diag_open diag f)

theorem diag_extreme (f : Fin F) (j : Fin F × Bool) (h : j.1 = f) :
    IsExtreme ℝ (Q.triangle diag j) (baseDiagonal (Q.quad f) (diag f)) := by
  subst f
  have ex := halfQuad_contact (Q.quad j.1) (diag j.1) j.2 (!j.2)
  rw [halfQuad_inter] at ex
  exact ex

theorem diag_body (f : Fin F) : Q.diagPoint diag f ∈ (Q.quad f).body :=
  (Q.quad f).convex.openSegment_subset ((Q.quad f).corners _).1
    ((Q.quad f).corners _).1 (Q.diag_open diag f)

theorem diag_frontier (f : Fin F) : Q.diagPoint diag f ∈ frontier K :=
  (Q.skin _).mpr ⟨f,Q.diag_body diag f⟩

theorem diag_forces (f : Fin F) {A : Set X}
    (ex : IsExtreme ℝ (Q.quad f).body A) (cv : Convex ℝ A)
    (hit : Q.diagPoint diag f ∈ A) : (Q.quad f).body ⊆ A := by
  have openHit := Q.diag_open diag f
  obtain ⟨a,b⟩ := ex.2 ((Q.quad f).corners _).1 ((Q.quad f).corners _).1 hit openHit
  obtain ⟨z,u,w⟩ := (Q.quad f).diagonals
  apply (Q.quad f).center_forces ex cv _ u w
  apply cv.openSegment_subset a b
  cases diag f
  · exact u
  · exact w

theorem diag_unique (f g : Fin F) (hit : Q.diagPoint diag f ∈ (Q.quad g).body) : g = f := by
  have all := Q.diag_forces diag f (Q.meet f g)
    ((Q.quad f).convex.inter (Q.quad g).convex) ⟨Q.diag_body diag f,hit⟩
  have sub : (Q.quad f).body ⊆ (Q.quad g).body := fun _ hx => (all hx).2
  have rev := Q.meet g f
  rw [inter_eq_self_of_subset_right sub] at rev
  exact (Q.unique (Quad.rigid rev)).symm

theorem diag_through (f : Fin F) (j : Fin F × Bool) :
    Q.diagPoint diag f ∈ Q.triangle diag j ↔ j.1 = f :=
  ⟨fun hit => Q.diag_unique diag f _ (halfQuad_subset (Q.quad j.1) (diag j.1) j.2 hit),
    fun h => (Q.diag_extreme diag f j h).1 (Q.diag_mem diag f)⟩

theorem diag_injective : Function.Injective (Q.diagPoint diag) := by
  intro f g eq
  exact Q.diag_unique diag g f (eq ▸ Q.diag_body diag f)

theorem diag_fresh (f g : Fin F) (k : Fin 4) :
    (Q.quad g).v k ≠ Q.diagPoint diag f := by
  intro e
  have ex := Q.corner_transfer g k (g:=f) (e.symm ▸ Q.diag_body diag f)
  rw [e] at ex
  obtain ⟨a,b⟩ := ex.2 ((Q.quad f).corners _).1 ((Q.quad f).corners _).1 (Q.diag_open diag f)
  exact (by decide : ∀ i : Fin 4, i ≠ i + 2) _ ((Q.quad f).inj (a.trans b.symm))

theorem diag_rational (f : Fin F) (h : Q.Rational) : RationalPoint (Q.diagPoint diag f) := by
  have half : PolyHex.Rational.Scalar (1/2) := ⟨1/2,by norm_num⟩
  intro k
  exact (half.mul (h f (diagStart (diag f)) k)).add
    (half.mul (h f (diagStart (diag f)+2) k))

theorem diag_off_edges (f : Fin F) (j : Fin q) : Q.diagPoint diag f ∉ Q.edge j := by
  intro hit
  obtain ⟨g,h,ne,inc⟩ := Q.twice j
  have known (k : Fin F) (alt : k = g ∨ k = h) : k = f := by
    obtain ⟨i,hi⟩ := (inc k).mpr alt
    have inside : Q.edge j ⊆ (Q.quad k).body := by
      rw [← hi,Q.face_edge_eq]
      exact ((Q.quad k).sides i).1
    exact Q.diag_unique diag f k (inside hit)
  exact ne ((known g (.inl rfl)).trans (known h (.inr rfl)).symm)

theorem diag_on_diagonal (f g : Fin F) :
    Q.diagPoint diag f ∈ baseDiagonal (Q.quad g) (diag g) ↔ g = f := by
  refine ⟨?_,fun e => e.symm ▸ Q.diag_mem diag f⟩
  intro hit
  exact (Q.diag_through diag f (g,false)).mp
    ((Q.diag_extreme diag g (g,false) rfl).1 hit)

#print axioms diag_off_edges
#print axioms diag_on_diagonal
#print axioms diag_open
#print axioms diag_mem
#print axioms diag_extreme
#print axioms diag_body
#print axioms diag_frontier
#print axioms diag_forces
#print axioms diag_unique
#print axioms diag_through
#print axioms diag_injective
#print axioms diag_fresh
#print axioms diag_rational

end PolyHex.Prescribed.Grid
