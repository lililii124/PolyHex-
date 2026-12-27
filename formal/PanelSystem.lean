import SideSolid
import BeltInterface

/-!
# Upper quadrilaterals and the edges on the mirror

Only the cover and the incidence of each rim edge in some upper panel
are needed. The wall equation of a panel follows from its crossing
diagonals. All the contacts with the rim follow from panel contacts.
-/
namespace PolyHex.Reflection
open Set Cubical Prescribed
noncomputable section
variable {ι κ τ : Type} {P : Supports ι}

abbrev sheet (g : Quad) : Set Point := flat.symm '' g.body
abbrev strand (e : Plane × Plane) : Set Plane := segment ℝ e.1 e.2

structure Panels (P : Supports ι) (κ τ : Type) where
  g : κ → Quad
  edge : τ → Plane × Plane
  bounds : HeightBound P
  upper_cover : (⋃ i, sheet (g i)) = surface P
  rim_cover : (⋃ j, strand (edge j)) = rim P
  unique : Function.Injective (fun i => (g i).body)
  edge_unique : Function.Injective (fun j => strand (edge j))
  ne : ∀ j, (edge j).1 ≠ (edge j).2
  meet : ∀ i j, IsExtreme ℝ (sheet (g i)) (sheet (g i) ∩ sheet (g j))
  along : ∀ j, ∃ i, IsExtreme ℝ (sheet (g i)) (liftRim (strand (edge j)))

theorem panel_wall (g : Quad) (sub : sheet g ⊆ surface P) :
    ∃ i, ∀ v ∈ sheet g, P.n i v.1 + P.a i * v.2 = P.c i := by
  obtain ⟨z,u,w⟩ := g.diagonals
  have hz : z ∈ g.body := (convex_convexHull ℝ _).segment_subset
    (g.corners 0).1 (g.corners 2).1 (openSegment_subset_segment ℝ _ _ u)
  obtain ⟨i,tight⟩ := (sub (mem_image_of_mem _ hz)).2
  let L := radialNormal P i
  change L z = P.c i at tight
  have le (j) : L (g.v j) ≤ P.c i := (sub (radial_vertex g j)).1.2 i
  have eq (j k) (hh : z ∈ openSegment ℝ (g.v j) (g.v k)) :
      L (g.v j) = P.c i ∧ L (g.v k) = P.c i := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hh
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at tight
    have ha' := mul_le_mul_of_nonneg_left (le j) ha.le
    have hb' := mul_le_mul_of_nonneg_left (le k) hb.le
    have comb : a * P.c i + b * P.c i = P.c i := by rw [← add_mul,hab,one_mul]
    constructor
    · apply mul_left_cancel₀ ha.ne'
      linarith only [ha',hb',comb,tight]
    · apply mul_left_cancel₀ hb.ne'
      linarith only [ha',hb',comb,tight]
  have verts : range g.v ⊆ {x | L x = P.c i} := by
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact (eq 0 2 u).1
    · exact (eq 1 3 w).1
    · exact (eq 0 2 u).2
    · exact (eq 1 3 w).2
  refine ⟨i,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact convexHull_min verts (convex_hyperplane L.isLinear _) hx

namespace Panels
variable (D : Panels P κ τ)
abbrev patch (i) := sheet (D.g i)
abbrev edgeSet (j) := strand (D.edge j)

theorem patch_sub (i) : D.patch i ⊆ surface P :=
  (subset_iUnion (fun k => D.patch k) i).trans D.upper_cover.subset

theorem edge_sub (j) : D.edgeSet j ⊆ rim P :=
  (subset_iUnion (fun k => D.edgeSet k) j).trans D.rim_cover.subset

theorem patch_up (i) : ∀ v ∈ D.patch i, 0 ≤ v.2 := fun _ h => (D.patch_sub i h).1.1

theorem patch_nonempty (i) : (D.patch i).Nonempty := ⟨_,radial_vertex (D.g i) 0⟩

theorem edge_nonempty (j) : (D.edgeSet j).Nonempty := ⟨_,left_mem_segment ℝ _ _⟩

theorem patch_convex (i) : Convex ℝ (D.patch i) := radial_convex (D.g i)

theorem patch_injective : Function.Injective D.patch := by
  intro i k h
  exact D.unique (Set.image_injective.mpr flat.symm.injective h)

def wall (i) := Classical.choose (panel_wall (D.g i) (D.patch_sub i))

theorem equation (i) : ∀ v ∈ D.patch i,
    P.n (D.wall i) v.1 + P.a (D.wall i) * v.2 = P.c (D.wall i) :=
  Classical.choose_spec (panel_wall (D.g i) (D.patch_sub i))

theorem seam (i j) :
    IsExtreme ℝ (D.patch i) (D.patch i ∩ liftRim (D.edgeSet j)) ∧
    IsExtreme ℝ (liftRim (D.edgeSet j)) (D.patch i ∩ liftRim (D.edgeSet j)) := by
  obtain ⟨k,hk⟩ := D.along j
  have a := D.meet i k
  have b := D.meet k i
  rw [inter_comm] at b
  have c := b.inter hk
  rw [inter_assoc,inter_eq_self_of_subset_right hk.1] at c
  exact ⟨a.trans (c.mono inter_subset_right
    (subset_inter inter_subset_left (inter_subset_right.trans hk.1))),
    c.mono hk.1 inter_subset_right⟩

theorem rim_meet (j k) :
    IsExtreme ℝ (D.edgeSet j) (D.edgeSet j ∩ D.edgeSet k) := by
  obtain ⟨i,h⟩ := D.along j
  have ex := h.inter (D.seam i k).1
  rw [← inter_assoc,inter_eq_self_of_subset_left h.1] at ex
  refine ⟨inter_subset_left,?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
  have hit := ex.2 (h.1 (show (x,0) ∈ liftRim (D.edgeSet j) from ⟨hx,rfl⟩))
    (h.1 (show (y,0) ∈ liftRim (D.edgeSet j) from ⟨hy,rfl⟩))
    (show (a • x + b • y,0) ∈ liftRim (D.edgeSet j) ∩ liftRim (D.edgeSet k) from
      ⟨⟨hz.1,rfl⟩,⟨hz.2,rfl⟩⟩)
    ⟨a,b,ha,hb,hab,Prod.ext rfl (by simp)⟩
  exact ⟨⟨hx,hit.1.2.1⟩,⟨hy,hit.2.2.1⟩⟩

end Panels

#print axioms panel_wall
#print axioms Panels.patch_sub
#print axioms Panels.edge_sub
#print axioms Panels.patch_up
#print axioms Panels.patch_nonempty
#print axioms Panels.edge_nonempty
#print axioms Panels.patch_convex
#print axioms Panels.patch_injective
#print axioms Panels.equation
#print axioms Panels.seam
#print axioms Panels.rim_meet
end
end PolyHex.Reflection
