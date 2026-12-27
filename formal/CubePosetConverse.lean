import CubeFacesIff
import HullVertices

/-!
# Recovering a hex cell from an unlabeled cubical face poset

For a compact convex body an abstract order isomorphism supplies
the eight labels by mapping singleton corner faces to singleton
extreme points. Finiteness of the vertices follows from the poset.
No separate assumption on the edges, facets or dimension is needed.
-/
namespace PolyHex.Cubical
open Set

private abbrev Products := {U : Set Corner // Subcube U}

private def atom (u : Corner) : Products :=
  ⟨{u},subcube_iff_walk.mpr (by
    intro v w hv hw
    rw [mem_singleton_iff] at hv hw
    rw [hv,hw]
    exact ⟨rfl,rfl⟩)⟩

private theorem pair_iff (u v : Corner) :
    Adj u v ↔ u ≠ v ∧ Subcube {u,v} := by
  let c := CubeExample.cell
  have seg : c.cornerHull {u,v} = segment ℝ (c.corner u) (c.corner v) := by
    rw [HexCell.cornerHull,image_insert_eq,image_singleton,convexHull_pair]
  rw [c.edges,← seg]
  refine and_congr_right (fun _ => ⟨fun h => ?_,c.subcube_extreme⟩)
  have sub := c.face_subcube (convex_convexHull ℝ _) h
  change Subcube (c.corner ⁻¹' c.cornerHull {u,v}) at sub
  rwa [c.cornerHull_preimage] at sub

variable {B : Set X} (e : Products ≃o FacePoset B)

private def point (x : (B.extremePoints ℝ)) : FacePoset B :=
  ⟨{x.val},convex_singleton _,isExtreme_singleton.mpr x.property⟩

include e in
private theorem finite_extreme : (B.extremePoints ℝ).Finite := by
  classical
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun x : B.extremePoints ℝ => e.symm (point x))
  intro x y eq
  have he : ({x.val} : Set X) = {y.val} := congrArg Subtype.val (e.symm.injective eq)
  exact Subtype.ext (singleton_eq_singleton_iff.mp he)

private theorem nonempty_iff (U : Products) : (e U).val.Nonempty ↔ U.val.Nonempty := by
  constructor
  · intro h
    by_contra bad
    let bot : FacePoset B := ⟨∅,convex_empty,empty_subset _,fun _ _ _ _ _ hx => hx.elim⟩
    have lo : U ≤ e.symm bot := fun x hx => (bad ⟨x,hx⟩).elim
    have le : e U ≤ bot := e.le_symm_apply.mp lo
    exact not_nonempty_empty (h.mono le)
  · intro h
    by_contra bad
    let bot : Products := ⟨∅,subcube_iff_walk.mpr (fun _ _ hx => hx.elim)⟩
    have lo : e U ≤ e bot := fun x hx => (bad ⟨x,hx⟩).elim
    have le : U ≤ bot := e.le_iff_le.mp lo
    exact not_nonempty_empty (h.mono le)

private theorem atom_point (hc : IsCompact B) (cv : Convex ℝ B) (u : Corner) :
    ∃ x, x ∈ B.extremePoints ℝ ∧ (e (atom u)).val = {x} := by
  have ne := (nonempty_iff e (atom u)).mpr (singleton_nonempty u)
  obtain ⟨x,hx,mem⟩ := HullVertices.face_has_vertex hc cv (finite_extreme e)
    (e (atom u)).property.1 (e (atom u)).property.2 ne
  let b := point (B := B) ⟨x,hx⟩
  have le : b ≤ e (atom u) := singleton_subset_iff.mpr mem
  have sub : (e.symm b).val ⊆ {u} := e.symm_apply_le.mpr le
  have n : (e.symm b).val.Nonempty := by
    rw [← nonempty_iff e,e.apply_symm_apply]
    exact singleton_nonempty x
  have eq : e.symm b = atom u := Subtype.ext (n.subset_singleton_iff.mp sub)
  rw [← eq,e.apply_symm_apply]
  exact ⟨x,hx,rfl⟩

private theorem from_products (hc : IsCompact B) (cv : Convex ℝ B)
    (iso : Products ≃o FacePoset B) : ∃ c : HexCell, c.body = B := by
  choose p vertex atPoint using atom_point iso hc cv
  have inj : Function.Injective p := by
    intro u v he
    have eq : iso (atom u) = iso (atom v) :=
      Subtype.ext (by rw [atPoint,atPoint,he])
    exact singleton_eq_singleton_iff.mp (congrArg Subtype.val (iso.injective eq))
  have hit (u : Corner) (U : Products) : p u ∈ (iso U).val ↔ u ∈ U.val := by
    rw [← singleton_subset_iff,← atPoint]
    have incl : iso (atom u) ≤ iso U ↔ atom u ≤ U := iso.le_iff_le
    exact incl.trans singleton_subset_iff
  have vertices : B.extremePoints ℝ = range p := by
    apply Subset.antisymm _ (range_subset_iff.mpr vertex)
    intro x hx
    let b := point (B := B) ⟨x,hx⟩
    have ne : (iso.symm b).val.Nonempty := by
      rw [← nonempty_iff iso,iso.apply_symm_apply]
      exact singleton_nonempty x
    obtain ⟨u,hu⟩ := ne
    have h := (hit u _).mpr hu
    rw [iso.apply_symm_apply] at h
    exact ⟨u,h⟩
  have hull := HullVertices.eq_hull hc cv (finite_extreme iso)
  rw [vertices] at hull
  have pre (S : FacePoset B) : p ⁻¹' S.val = (iso.symm S).val := by
    ext u
    rw [mem_preimage,← hit,iso.apply_symm_apply]
  have edge (u v : Corner) : IsExtreme ℝ B (segment ℝ (p u) (p v)) ↔ Subcube {u,v} := by
    constructor
    · intro h
      let S : FacePoset B := ⟨_,convex_segment _ _,h⟩
      have eq : (iso.symm S).val = {u,v} := by
        rw [← pre]
        ext w
        change p w ∈ segment ℝ (p u) (p v) ↔ w = u ∨ w = v
        constructor
        · intro hw
          have he := (mem_extremePoints_iff_forall_segment.mp (vertex w)).2
            _ (vertex u).1 _ (vertex v).1 hw
          exact he.imp (fun l => (inj l).symm) (fun r => (inj r).symm)
        · rintro (rfl|rfl)
          · exact left_mem_segment _ _ _
          · exact right_mem_segment _ _ _
      exact eq ▸ (iso.symm S).property
    · intro h
      let U : Products := ⟨{u,v},h⟩
      have ex := (iso U).property.2
      have eq := HullVertices.face_hull hc cv (finite_extreme iso) (iso U).property.1 ex
      rw [vertices,inter_comm,← image_preimage_eq_inter_range,pre,iso.symm_apply_apply] at eq
      change (iso U).val = convexHull ℝ (p '' {u,v}) at eq
      rw [image_insert_eq,image_singleton,convexHull_pair] at eq
      rwa [← eq]
  refine ⟨⟨p,inj,B,hull,hc.isClosed,vertex,?_,?_⟩,rfl⟩
  · intro u v
    rw [edge,pair_iff]
  · intro S cs ex u v hu hv
    have sub : Subcube (p ⁻¹' S) := by
      rw [show p ⁻¹' S = _ from pre ⟨S,cs,ex⟩]
      exact (iso.symm _).property
    exact subcube_iff_walk.mp sub u v hu hv

/-- Equivalence with the definition using the unlabeled geometric face
poset of the unit cube. The ordered sets include both improper faces. -/
theorem hexCell_iff_unitCube (B : Set X) :
    (∃ c : HexCell, c.body = B) ↔
      IsCompact B ∧ Convex ℝ B ∧ Nonempty (FacePoset B ≃o FacePoset CubeExample.cube) := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c.hull.symm ▸ (finite_range c.corner).isCompact_convexHull,
      c.convex,⟨c.unitCubeIso⟩⟩
  · rintro ⟨hc,cv,⟨iso⟩⟩
    exact from_products hc cv (CubeExample.cell.faceOrderIso.trans iso.symm)

#print axioms hexCell_iff_unitCube
end PolyHex.Cubical
