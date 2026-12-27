import ActualPaths
import ForestPairs
import TransportFrames

/-!
# Projective frames on the retained routes

Fixed darts correspond bijectively to the prescribed quadrilaterals.
The endpoint involution therefore pairs the actual faces. A path has
exactly two ends, and one positive weight function fits both pyramids
and every intermediate tetrahedron.
-/
namespace PolyHex.Prescribed.Peaks.Retained
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  (R : p.Retained s)

noncomputable section

def leafEquiv : Fin F ≃ R.track.Tips :=
  Equiv.ofBijective (fun f => ⟨R.leaf f,R.leaf_turn f⟩) (by
    constructor
    · intro f g eq
      exact R.leaf_injective (congrArg Subtype.val eq)
    · rintro ⟨d,hd⟩
      obtain ⟨f,eq⟩ := (R.tip_iff d).mp hd
      exact ⟨f,Subtype.ext eq.symm⟩)

theorem path_count : 2 * Nat.card R.track.Paths = F := by
  rw [R.track.paths_count, ← Nat.card_congr R.leafEquiv,
    Nat.card_eq_fintype_card,Fintype.card_fin]

def partner (f : Fin F) : Fin F :=
  R.leafEquiv.symm ⟨R.track.finish (R.leaf f),R.track.tip _⟩

theorem leaf_partner (f : Fin F) : R.leaf (R.partner f) = R.track.finish (R.leaf f) :=
  congrArg Subtype.val (R.leafEquiv.apply_symm_apply ⟨_, R.track.tip (R.leaf f)⟩)

theorem partner_involutive : Function.Involutive R.partner := by
  intro f
  apply R.leaf_injective
  rw [R.leaf_partner,R.leaf_partner,R.track.return_tip _ (R.leaf_turn f)]

theorem partner_ne (f : Fin F) : R.partner f ≠ f := by
  intro eq
  exact R.track.no_return _ ((R.leaf_partner f).symm.trans (congrArg R.leaf eq))

theorem partner_path (f : Fin F) :
    R.track.path (R.leaf (R.partner f)) = R.track.path (R.leaf f) := by
  rw [R.leaf_partner,R.track.path_finish]

theorem leaf_path_iff (f g : Fin F) :
    R.track.path (R.leaf f) = R.track.path (R.leaf g) ↔ f = g ∨ f = R.partner g := by
  rw [R.track.path_eq,← R.track.mate,R.track.return_tip _ (R.leaf_turn g),
    ← R.leaf_partner,← R.leaf_partner]
  constructor
  · rintro (a|a)
    · exact Or.inl (R.partner_involutive.injective (R.leaf_injective a))
    · exact Or.inr ((R.partner_involutive f).symm.trans (congrArg R.partner (R.leaf_injective a)))
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (congrArg R.leaf (R.partner_involutive g))

theorem path_pair (P : R.track.Paths) :
    ∃ f g, f ≠ g ∧ ∀ h, R.track.path (R.leaf h) = P ↔ h = f ∨ h = g := by
  obtain ⟨f,hf⟩ := (R.tip_iff _).mp (R.track.first_tip P)
  have hp := R.track.path_first P
  rw [hf] at hp
  exact ⟨f,R.partner f,(R.partner_ne f).symm,fun h => hp ▸ R.leaf_path_iff h f⟩

structure RouteFrames where
  weight : R.track.Paths → X → ℝ
  positive : ∀ P x, 0 < weight P x
  ends : ∀ f, s.Fits f (z f) (weight (R.track.path (R.leaf f)))
  tetra : ∀ P (w : Frame.Four → X), AffineIndependent ℝ w →
    ∃ e : Projection.H ≃ₗ[ℝ] Projection.H,
      Frame.Realizes e.toLinearMap Frame.referenceTetra w (fun i => weight P (w i))

theorem route_frames : Nonempty R.RouteFrames := by
  have each (P : R.track.Paths) : ∃ u : X → ℝ, (∀ x, 0 < u x) ∧
      (∀ h, R.track.path (R.leaf h) = P → s.Fits h (z h) u) ∧
      ∀ w : Frame.Four → X, AffineIndependent ℝ w →
        ∃ e : Projection.H ≃ₗ[ℝ] Projection.H,
          Frame.Realizes e.toLinearMap Frame.referenceTetra w (fun i => u (w i)) := by
    obtain ⟨f,g,ne,pair⟩ := R.path_pair P
    obtain ⟨u,pos,left,right,tet⟩ := p.synchronize s ne
    refine ⟨u,pos,?_,tet⟩
    intro h eq
    rcases (pair h).mp eq with rfl|rfl
    · exact left
    · exact right
  choose weight pos fits tet using each
  exact ⟨⟨weight,pos,fun f => fits _ f rfl,tet⟩⟩

namespace RouteFrames
variable {R} (A : R.RouteFrames)

theorem weight_rev (d : R.Dart) :
    A.weight (R.track.path (R.track.rev d)) = A.weight (R.track.path d) :=
  congrArg A.weight (R.track.path_rev d)

theorem weight_turn (d : R.Dart) :
    A.weight (R.track.path (R.track.turn d)) = A.weight (R.track.path d) :=
  congrArg A.weight (R.track.path_turn d)

theorem other_end (f : Fin F) :
    s.Fits (R.partner f) (z (R.partner f)) (A.weight (R.track.path (R.leaf f))) := by
  rw [← R.partner_path f]
  exact A.ends _

end RouteFrames

#print axioms leafEquiv
#print axioms path_count
#print axioms leaf_partner
#print axioms partner_involutive
#print axioms partner_ne
#print axioms partner_path
#print axioms leaf_path_iff
#print axioms path_pair
#print axioms route_frames
#print axioms RouteFrames.weight_rev
#print axioms RouteFrames.weight_turn
#print axioms RouteFrames.other_end

end
end PolyHex.Prescribed.Peaks.Retained
