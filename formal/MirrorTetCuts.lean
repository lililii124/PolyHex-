import MirrorTetRim

/-!
# Distinct subdivisions of the mirror edges

Each cut belongs to the relative interior of its own rim edge. The
closed triangles containing it therefore identify that rim edge
uniquely. No coordinate value of a cut is fixed in this verification.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
noncomputable section

variable (cut : Fin 3 → X)
  (inside : ∀ k, cut k ∈ openSegment ℝ (tip k false) (tip k true))

def part (s : Fin 3 × Bool) : Plane × Plane :=
  (foot (tip s.1 s.2),foot (cut s.1))

include inside

theorem cut_mem (k : Fin 3) : cut k ∈ segment ℝ (tip k false) (tip k true) :=
  openSegment_subset_segment ℝ _ _ (inside k)

theorem cut_ground (k : Fin 3) : flat (foot (cut k),0) = cut k :=
  edge_ground k (cut_mem cut inside k)

theorem cut_incidence (k l : Fin 3) : cut k ∈ Tri (face l) ↔ k = l := by
  have base := ((edge_char k _).mp (cut_mem cut inside k)).1
  constructor
  · intro hit
    have p := (tri_meet k l).2 (tip_mem k false) (tip_mem k true) ⟨base,hit⟩ (inside k)
    have a := (tip_in k l false).mp p.1.2
    have b := (tip_in k l true).mp p.2.2
    exact (by decide : ∀ k l, tipSlot k false ≠ omitted l →
      tipSlot k true ≠ omitted l → k = l) k l a b
  · rintro rfl
    exact base

theorem tip_ne_cut (k : Fin 3) (b : Bool) : tip k b ≠ cut k := by
  obtain ⟨l,ne,e⟩ := (by decide : ∀ k b, ∃ l, k ≠ l ∧ tipSlot k b ≠ omitted l) k b
  intro eq
  have hit := (tip_in k l b).mpr e
  rw [eq] at hit
  exact ne ((cut_incidence cut inside k l).mp hit)

theorem part_ne (s : Fin 3 × Bool) : (part cut s).1 ≠ (part cut s).2 := by
  change foot (tip s.1 s.2) ≠ foot (cut s.1)
  intro e
  apply tip_ne_cut cut inside s.1 s.2
  exact (tip_ground s.1 s.2).symm.trans
    ((congrArg (fun p => flat (p,0)) e).trans (cut_ground cut inside s.1))

theorem part_segment (s : Fin 3 × Bool) :
    flat '' liftRim (strand (part cut s)) = segment ℝ (tip s.1 s.2) (cut s.1) := by
  change flat '' liftRim (segment ℝ (foot (tip s.1 s.2)) (foot (cut s.1))) = _
  rw [flat_liftRim_segment,tip_ground,cut_ground cut inside]

theorem part_mem (s : Fin 3 × Bool) (p : Plane) :
    p ∈ strand (part cut s) ↔ flat (p,0) ∈ segment ℝ (tip s.1 s.2) (cut s.1) := by
  rw [← part_segment cut inside,flat.injective.mem_set_image]
  exact ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩

theorem part_cover : (⋃ s, strand (part cut s)) = Reflection.rim P := by
  ext p
  rw [rim_mem,mem_iUnion]
  have split (k) : segment ℝ (tip k false) (tip k true) =
      segment ℝ (tip k false) (cut k) ∪ segment ℝ (tip k true) (cut k) := by
    rw [QuadNet.Edge.split (cut_mem cut inside k),segment_symm ℝ (cut k) (tip k true)]
  constructor
  · rintro ⟨⟨k,b⟩,h⟩
    refine ⟨k,(split k).symm.subset ?_⟩
    have t := (part_mem cut inside (k,b) p).mp h
    cases b
    · exact Or.inl t
    · exact Or.inr t
  · rintro ⟨k,h⟩
    rw [split] at h
    rcases h with a|a
    · exact ⟨(k,false),(part_mem cut inside (k,false) p).mpr a⟩
    · exact ⟨(k,true),(part_mem cut inside (k,true) p).mpr a⟩

theorem part_unique : Function.Injective (fun s => strand (part cut s)) := by
  rintro ⟨k,b⟩ ⟨l,c⟩ h
  have eq : segment ℝ (tip k b) (cut k) = segment ℝ (tip l c) (cut l) :=
    (part_segment cut inside (k,b)).symm.trans
      ((congrArg (fun E => flat '' liftRim E) h).trans (part_segment cut inside (l,c)))
  have mem := eq.subset (right_mem_segment ℝ _ _)
  have e := (cut_incidence cut inside k l).mp
    ((convex_convexHull ℝ _).segment_subset (tip_mem l c)
      ((cut_incidence cut inside l l).mpr rfl) mem)
  subst l
  have ext := segment_endpoint (tip k b) (cut k)
  rw [eq,← convexHull_pair] at ext
  have incl : tip k b ∈ ({tip k c,cut k} : Set X) := extremePoints_convexHull_subset ext
  have same := (mem_insert_iff.mp incl).resolve_right (tip_ne_cut cut inside k b)
  exact Prod.ext rfl (tip_injective k same)

#print axioms cut_mem
#print axioms cut_ground
#print axioms cut_incidence
#print axioms tip_ne_cut
#print axioms part_ne
#print axioms part_segment
#print axioms part_mem
#print axioms part_cover
#print axioms part_unique
end
end PolyHex.MirrorTet
