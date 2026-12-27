import BoundaryQuadContact

/-!
# Boundary input without edge labels

The input consists of cyclic quadruples of points. Their hulls cover the
frontier, every pair is face-to-face in both orders, and each geometric
side has exactly two incident quads. Numbering actual segments, then
orienting each segment once, supplies the incidence data of a Grid.
-/
namespace PolyHex.Prescribed
open Set Cubical BoundaryQuads

structure BoundaryFaces (K : Set X) {F : ℕ} (v : Fin F → Fin 4 → X) : Prop where
  strict : ∀ f, StrictPlanar (v f)
  meet : ∀ f g, f ≠ g → Contact (v f) (body (v f) ∩ body (v g))
  twice : ∀ E, (∃ f j, side (v f) j = E) →
    ∃ f g, f ≠ g ∧ ∀ h, (∃ j, side (v h) j = E) ↔ h = f ∨ h = g
  skin : ∀ x, x ∈ frontier K ↔ ∃ f, x ∈ body (v f)

variable {K : Set X} {F q : ℕ}

theorem Grid.boundaryFaces (Q : Grid K F q) :
    BoundaryFaces K (fun f => (Q.quad f).v) := by
  refine ⟨fun f => (Q.quad f).strictPlanar,?_,?_,Q.skin⟩
  · intro f g ne
    refine (contact_iff _ ((Q.quad f).convex.inter (Q.quad g).convex)).mpr ⟨Q.meet f g,?_⟩
    intro sub
    have inc : (Q.quad f).body ⊆ (Q.quad g).body := sub.trans inter_subset_right
    have rev := Q.meet g f
    rw [inter_eq_self_of_subset_right inc] at rev
    exact ne (Q.unique (Quad.rigid rev))
  · rintro _ ⟨a,i,rfl⟩
    obtain ⟨f,g,ne,use⟩ := Q.twice (Q.face_edge a i)
    refine ⟨f,g,ne,fun h => ?_⟩
    rw [← use]
    apply exists_congr
    intro j
    change segment ℝ ((Q.quad h).v j) ((Q.quad h).v (j+1)) =
      segment ℝ ((Q.quad a).v i) ((Q.quad a).v (i+1)) ↔ _
    rw [← Q.face_edge_eq,← Q.face_edge_eq]
    exact ⟨fun eq => Q.different eq,fun eq => congrArg Q.edge eq⟩

theorem BoundaryFaces.number {G : Fin F → Quad}
    (h : BoundaryFaces K (fun f => (G f).v)) :
    ∃ q, ∃ Q : Grid K F q, Q.quad = G := by
  let seg : Fin F × Fin 4 → Set X := fun p => side (G p.1).v p.2
  let J := range seg
  letI : Finite J := (finite_range seg).to_subtype
  let e := (Finite.equivFin J).symm
  let atSide := fun (f : Fin F) (j : Fin 4) => e.symm ⟨seg (f,j),mem_range_self (f,j)⟩
  have key (f j k) : atSide f j = k ↔ side (G f).v j = (e k).val := by
    rw [← e.injective.eq_iff]
    unfold atSide
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext_iff
  have position (k) : ∃ f j, side (G f).v j = (e k).val := by
    obtain ⟨⟨f,j⟩,eq⟩ := (e k).property
    exact ⟨f,j,eq⟩
  choose f i matchSide using position
  let ends := fun k => ((G (f k)).v (i k),(G (f k)).v (i k+1))
  have ordered (k) : segment ℝ (ends k).1 (ends k).2 = (e k).val := matchSide k
  have whole (a b) (ne : a ≠ b) :
      IsExtreme ℝ (G a).body ((G a).body ∩ (G b).body) ∧
      ¬ (G a).body ⊆ (G a).body ∩ (G b).body :=
    (contact_iff _ ((G a).convex.inter (G b).convex)).mp (h.meet a b ne)
  refine ⟨Nat.card J,⟨G,ends,atSide,?_,?_,?_,?_,?_,?_,h.skin⟩,rfl⟩
  · intro a j k eq
    exact distinct (G a) (((key a j _).mp eq).trans ((key a k _).mp rfl).symm)
  · intro k
    obtain ⟨a,b,ne,use⟩ := h.twice _ ⟨f k,i k,matchSide k⟩
    exact ⟨a,b,ne,fun c => (exists_congr (fun j => key c j k)).trans (use c)⟩
  · intro a j
    let k := atSide a j
    have ne : (ends k).1 ≠ (ends k).2 := fun eq =>
      (by decide : ∀ r : Fin 4, r ≠ r+1) (i k) ((G (f k)).inj eq)
    exact segment_joins ne ((ordered k).trans ((key a j k).mp rfl).symm)
  · intro j k eq
    exact e.injective (Subtype.ext ((ordered j).symm.trans (eq.trans (ordered k))))
  · intro a b eq
    by_contra ne
    exact (whole a b ne).2 (subset_inter (Subset.refl _) eq.subset)
  · intro a b
    by_cases ne : a = b
    · subst b
      rw [inter_self]
    exact (whole a b ne).1

theorem boundaryFaces_iff (K : Set X) (v : Fin F → Fin 4 → X) :
    BoundaryFaces K v ↔ ∃ q, ∃ Q : Grid K F q, (fun f => (Q.quad f).v) = v := by
  constructor
  · intro h
    choose G eq using fun f => (h.strict f).exists_quad
    have all : (fun f => (G f).v) = v := funext eq
    obtain ⟨q,Q,same⟩ := BoundaryFaces.number (G:=G) (all.symm ▸ h)
    exact ⟨q,Q,by rw [same,all]⟩
  · rintro ⟨q,Q,rfl⟩
    exact Q.boundaryFaces

#print axioms BoundaryFaces
#print axioms Grid.boundaryFaces
#print axioms BoundaryFaces.number
#print axioms boundaryFaces_iff
end PolyHex.Prescribed
