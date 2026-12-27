import HatLines
import CompatibleHat
import CompatibleTransport
import RationalMoves
import Rational

/-!
# Rationalize a prescribed triangulation without increasing its size

One vertex is moved at a time. The displacement is shared by every
incident tetrahedron and extends by zero throughout the exterior. The
admissible target positions form an open neighborhood in real space.
-/
namespace PolyHex.Prescribed.Compatible
open Set Cubical Filter Topology
noncomputable section

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} {v : X}

namespace Hat
variable (P : t.Hat v)

theorem slide_closed (d : Domain K) (D : X) : IsClosedMap (slide D P.f) := by
  intro s hs
  have cont : Continuous (slide D P.f) :=
    (P.continuous.smul continuous_const).add continuous_id
  have fixed (x : X) (hx : x ∉ interior K) : slide D P.f x = x := by
    rw [slide,P.outside x hx,zero_smul,zero_add]
  have cut : slide D P.f '' s =
      (slide D P.f '' (K ∩ s)) ∪ ((interior K)ᶜ ∩ s) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      by_cases hi : y ∈ interior K
      · exact .inl ⟨y,⟨interior_subset hi,hy⟩,rfl⟩
      · exact .inr (by rw [fixed y hi]; exact ⟨hi,hy⟩)
    · rintro (⟨y,hy,rfl⟩|⟨hx,hs⟩)
      · exact ⟨y,hy.2,rfl⟩
      · exact ⟨x,hs,fixed x hx⟩
  rw [cut]
  exact ((d.compact.inter_right hs).image cont).isClosed.union
    (isOpen_interior.isClosed_compl.inter hs)

include P in
theorem move (d : Domain K) :
    ∃ w : Compatible Q diag T, ∀ i j,
      (w.vertices i j = t.vertices i j ∧ t.vertices i j ≠ v) ∨ RationalPoint (w.vertices i j) := by
  choose L piece using P.piece
  let U := ⋂ i, {x : X | 0 < 1 + (L i).linear (x - v)}
  have op : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.add
      ((L i).linear.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)))
  have mem : v ∈ U := mem_iInter.mpr fun i => by
    change 0 < 1 + (L i).linear (v - v)
    simp
  obtain ⟨z,hz,rz⟩ := PolyHex.Rational.open_choice op ⟨v,mem⟩
  let D := z - v
  have slope : ∀ i, 0 < 1 + (L i).linear D := mem_iInter.mp hz
  have bij : Function.Bijective (slide D P.f) :=
    slide_bijective fun y => P.roots d D y (P.line_strict L piece D slope y)
  have cont : Continuous (slide D P.f) :=
    (P.continuous.smul continuous_const).add continuous_id
  let f : X ≃ₜ X := Homeomorph.homeomorphOfContinuousClosed
    (Equiv.ofBijective (slide D P.f) bij) cont (P.slide_closed d D)
  have fix : EqOn f id (interior K)ᶜ := by
    intro x hx
    change P.f x • D + x = x
    rw [P.outside _ hx,zero_smul,zero_add]
  have aff (i) : ∃ a : X ≃ᵃ[ℝ] X, EqOn f a (Tet (t.vertices i)) := by
    obtain ⟨A,e⟩ := slide_affine D (L i) (slope i)
    refine ⟨A,fun x hx => ?_⟩
    change P.f x • D + x = A x
    rw [piece i x hx,e,slide]
  obtain ⟨w,eq⟩ := t.transport f fix aff
  refine ⟨w,fun i j => ?_⟩
  rw [eq i,Function.comp_apply]
  by_cases same : t.vertices i j = v
  · right
    rw [same]
    change RationalPoint (P.f v • (z - v) + v)
    rwa [P.at_v,one_smul,sub_add_cancel]
  · refine .inl ⟨?_,same⟩
    change P.f (t.vertices i j) • D + t.vertices i j = t.vertices i j
    rw [P.other i j same,zero_smul,zero_add]

#print axioms slide_closed
#print axioms move
end Hat

theorem rational_same_size (t : Compatible Q diag T) (d : Domain K) (hq : Q.Rational) :
    ∃ w : Compatible Q diag T, w.Rational := by
  apply t.rational_moves d hq
  intro w v hv mem
  obtain ⟨P⟩ := w.hat hv mem
  exact P.move d

#print axioms rational_same_size
end
end PolyHex.Prescribed.Compatible
