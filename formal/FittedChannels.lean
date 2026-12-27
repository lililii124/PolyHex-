import FilledChannels
import ColoredChannels
import MirrorBandRest
import MirrorBandLateral
import RemainderRational

/-!
# A complete mesh from the routed data

The local tetrahedra enter the global cover with the same ordered
vertices in physical space. This transports each side triangle and
its weight rule to the assembled cover without a second change of chart.
-/
namespace PolyHex.Prescribed.Routed
open Set Cubical MirrorBand

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} (B : Routed t)

theorem filled : ∃ G : Output Q, G.H ≤ 385568 * T ∧
    (B.frames.Rational → B.r.Rational → G.Rational) := by
  obtain ⟨b,N,corr,Y,_,_,realized,cols⟩ := B.openings.colored_install B.marking
  choose n C size tr keep along sides rat using fun u => (realized u).cover
  let V := N.unitedRest C tr keep
  have hit (i : N.Index) (d j t) : ∃ a, range ((Y i).side d j t) ⊆ range (V.v a) := by
    rcases i with ⟨u,i⟩
    obtain ⟨k,hk⟩ := (realized u).side_range (sides u) i d j t
    refine ⟨Finite.equivFin (Σ u, Fin (n u)) ⟨u,k⟩,?_⟩
    unfold V
    rw [N.unitedRest_v C tr keep u k]
    exact hk
  have fit (i : N.Index) : (Y i).Fits (N.solid i) := (realized i.1).fits i.2
  have lat (i : N.Index) : (N.batch i.1).lateral i.2 =
      ⋃ d, ⋃ j, ⋃ t, Tri ((Y i).side d j t) := (realized i.1).lateral i.2
  obtain ⟨G,num,rg⟩ := N.closed_output Y fit V B.marking corr cols lat hit B.domain
  refine ⟨G,num.trans ?_,fun ha hr => rg (fun i => (realized i.1).rational ha hr i.2)
    (N.unitedRest_rational C tr keep (fun u => rat u ha hr))⟩
  have small := fun u => (size u).2.1
  have tetra := fun u => (size u).2.2
  have nt : Nat.card (Σ u, Fin (n u)) ≤ 490 * T := by
    apply (B.routes.rest_count n small tetra).trans
    have parents : Nat.card (B.peaks.Part B.routes.split) ≤ 13 * T := B.parent_count
    have faces := t.face_bound
    omega
  have nf := B.frustum_bound N
  omega

#print axioms filled
end PolyHex.Prescribed.Routed
