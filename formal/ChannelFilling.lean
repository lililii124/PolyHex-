import MirrorBandContacts
import FillingAssembly
import ChannelCount

/-!
# Gluing the refined frusta

Every point in two distinct coarse solids is on an end face of each.
The intersection of those end faces witnesses the agreement of both
refinements, including contact in lower dimensions. The same end faces
contain the original boundary quads.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
open Set Cubical
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)
  {J : N.Index → Type} (L : ∀ i, HexFilling (N.solid i).cell.body (J i))
  (caps : ∀ i, (L i).HasFacet ((N.solid i).face 4).body ∧
    (L i).HasFacet ((N.solid i).face 5).body)

include caps in
theorem channel_cap (i : N.Index) {x}
    (hx : x ∈ ((N.solid i).face 4).body ∪ ((N.solid i).face 5).body) :
    ∃ k, x ∈ ((N.solid i).face k).body ∧
      Assembly.Face (N.solid i).cell.body ((N.solid i).face k).body ∧
      (L i).HasFacet ((N.solid i).face k).body := by
  have closed (k) : Assembly.Face (N.solid i).cell.body ((N.solid i).face k).body :=
    ⟨(finite_range _).isCompact_convexHull.isClosed,((N.solid i).face k).convex,
      ((N.solid i).facet k).1.2.2.2⟩
  rcases hx with h|h
  · exact ⟨4,h,closed 4,(caps i).1⟩
  · exact ⟨5,h,closed 5,(caps i).2⟩

include caps in
theorem channelAgree : HexFilling.Agree L := by
  intro i j ne x hi hj
  obtain ⟨f,hf,cf,lf⟩ := N.channel_cap L caps i (N.ends_only i j ne ⟨hi,hj⟩)
  obtain ⟨g,hg,cg,lg⟩ := N.channel_cap L caps j (N.ends_only j i ne.symm ⟨hj,hi⟩)
  refine ⟨((N.solid i).face f).body ∩ ((N.solid j).face g).body,⟨hf,hg⟩,
    (L i).face_of_face ((L i).face_of_facet lf) (cf.contact cg (N.meet i j)),?_⟩
  rw [inter_comm]
  exact (L j).face_of_face ((L j).face_of_facet lg) (cg.contact cf (N.meet j i))

def channelFill : HexFilling N.support (Σ i, J i) :=
  HexFilling.join L N.support_iff
    (fun i _ hx j hy => (FacetGeometry.interior_private (i:=i) (j:=j) N.regular hx hy).symm)
    (N.channelAgree L caps)

theorem channelFill_face {S} :
    (N.channelFill L caps).HasFace S ↔ ∃ i, (L i).HasFace S :=
  HexFilling.join_face L _ _ _

theorem channelFill_facet {S} :
    (N.channelFill L caps).HasFacet S ↔ ∃ i, (L i).HasFacet S :=
  HexFilling.join_facet L _ _ _

theorem channelFill_rat :
    (N.channelFill L caps).Rational ↔ ∀ i, (L i).Rational :=
  HexFilling.join_rat L _ _ _

include caps in
theorem channel_local_base (f : Fin F) : ∃ i, (L i).HasFacet (Q.quad f).body := by
  let g := Q.quad f
  obtain ⟨i,h⟩ := N.base f
  obtain ⟨x,a,d⟩ := g.diagonals
  have gx := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a
  have xf := (Q.skin x).mpr ⟨f,gx⟩
  have hi := h.1.2.2.2.1 gx
  have xb : x ∈ frontier (p.piece R.split i.1) :=
    ⟨subset_closure (N.inside i hi),fun h' => xf.2 (interior_mono (p.piece_in R.split i.1) h')⟩
  obtain ⟨k,hk,ck,lk⟩ := N.channel_cap L caps i ((N.placed i.1).ends_boundary i.2 ⟨hi,xb⟩)
  have ex := (h.1.2.2.2.inter ck.extreme).mono h.1.2.2.2.1 inter_subset_left
  have sub := (g.center_forces ex (g.convex.inter ck.convex) ⟨gx,hk⟩ a d).trans inter_subset_right
  have eq := h.2 _ ((N.solid i).facet k).1 sub
  rw [eq]
  exact ⟨i,lk⟩

theorem channelFill_base (f : Fin F) :
    (N.channelFill L caps).HasFacet (Q.quad f).body :=
  (N.channelFill_facet L caps).mpr (N.channel_local_base L caps f)

theorem channelFill_skin (S : Set X) :
    ((N.channelFill L caps).HasFacet S ∧ S ⊆ frontier K) ↔
      ∃ f, S = (Q.quad f).body := by
  constructor
  · rintro ⟨⟨i,h⟩,bd⟩
    obtain ⟨k,rfl⟩ := (((N.channelFill L caps).block i).listed _).mp h
    let g := ((N.channelFill L caps).block i).face k
    obtain ⟨x,a,d⟩ := g.diagonals
    obtain ⟨f,hf⟩ := (Q.skin x).mp
      (bd (g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a))
    exact ⟨f,(N.channelFill L caps).facet_eq_of_center h a d (N.channelFill_base L caps f) hf⟩
  · rintro ⟨f,rfl⟩
    exact ⟨N.channelFill_base L caps f,fun x hx => (Q.skin x).mpr ⟨f,hx⟩⟩

theorem channelFill_count : Nat.card (Σ _ : N.Index, Fin 332) = 332 * Nat.card N.Index := by
  rw [Nat.card_congr (Equiv.sigmaEquivProd N.Index (Fin 332)),Nat.card_prod,
    Nat.card_eq_fintype_card (α:=Fin 332),Fintype.card_fin,mul_comm]

theorem channelFill_bound {T : ℕ} (t : Compatible Q diag T) (hu : U ≤ 8*T + 2*F) :
    Nat.card (Σ _ : N.Index, Fin 332) ≤ 6308*T := by
  rw [N.channelFill_count]
  have := N.bound t hu
  omega

#print axioms channel_cap
#print axioms channelAgree
#print axioms channelFill
#print axioms channelFill_face
#print axioms channelFill_facet
#print axioms channelFill_rat
#print axioms channel_local_base
#print axioms channelFill_base
#print axioms channelFill_skin
#print axioms channelFill_count
#print axioms channelFill_bound

end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
