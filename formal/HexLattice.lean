import HexExpose
import HexTangent

/-!
# Recovering the cube graph and all maximal proper faces

A convex extreme subset containing two corners contains the first
step from either corner toward the other. If no coordinate is fixed
on its corners, it propagates by all three bit flips and is the hull.
-/
namespace PolyHex.HexSupport
open Cubical Set Prescribed CubeExample

private theorem step_table : ∀ u v,
    (first u v = u ∨ first u v = flip u 0 ∧ ¬ On (wall u 0) v) ∧
    (second u v = v ∨ second u v = flip v 2 ∧ ¬ On (wall v 2) u) := by decide

private theorem step_complete : ∀ u v,
    (first u v = u ∨ first u v = flip u 0) ∧
    (second u v = first u v ∨ second u v = flip (first u v) 1) ∧
    (v = second u v ∨ v = flip (second u v) 2) := by decide

private theorem all_steps {p : Corner → X} {S : Set X}
    (step : ∀ u i, p u ∈ S → p (flip u i) ∈ S)
    {u : Corner} (hu : p u ∈ S) (v : Corner) : p v ∈ S := by
  obtain ⟨a,b,c⟩ := step_complete u v
  have go {w x : Corner} {i : Fin 3} (eq : x = w ∨ x = flip w i) (h : p w ∈ S) : p x ∈ S :=
    eq.elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ step w i h)
  exact go c (go b (go a hu))

set_option maxHeartbeats 800000 in
private theorem adj_planes : ∀ u v, Adj u v → u ≠ v ∧
    ∃ f g, ∀ w, On f w ∧ On g w ↔ w = u ∨ w = v := by decide

private theorem adj_steps : ∀ u v : Corner, u ≠ v →
    (u = first u v ∨ v = first u v) → (u = second u v ∨ v = second u v) → Adj u v := by
  decide

namespace Planes
variable {p : Corner → X} (P : Planes p)

include P in
theorem walk {S : Set X} (cv : Convex ℝ S) (ex : IsExtreme ℝ (body p) S)
    {u v : Corner} (hu : p u ∈ S) (hv : p v ∈ S) :
    p (first u v) ∈ S ∧ p (second u v) ∈ S := by
  obtain ⟨a,b⟩ := step_table u v
  constructor
  · rcases a with eq|⟨eq,h⟩
    · rwa [eq]
    · rw [eq]
      exact P.neighbor cv ex hu hv h
  · rcases b with eq|⟨eq,h⟩
    · rwa [eq]
    · rw [eq]
      exact P.neighbor cv ex hv hu h

include P in
theorem edge_iff (u v : Corner) :
    Adj u v ↔ u ≠ v ∧ IsExtreme ℝ (body p) (segment ℝ (p u) (p v)) := by
  constructor
  · intro h
    obtain ⟨ne,f,g,table⟩ := adj_planes u v h
    have ex := (P.side_extreme f).inter (P.side_extreme g)
    have eq := PyramidFaces.generated_by_vertices
      ((side_convex p f).inter (side_convex p g)) ex
    have gen : range p ∩ (sideBody p f ∩ sideBody p g) = {p u,p v} := by
      ext x
      constructor
      · rintro ⟨⟨w,rfl⟩,hf,hg⟩
        exact ((table w).mp ⟨(P.side_iff f w).mp hf,(P.side_iff g w).mp hg⟩).imp
          (congrArg p) (congrArg p)
      · have hit (w : Corner) (hw : w = u ∨ w = v) :
            p w ∈ range p ∩ (sideBody p f ∩ sideBody p g) :=
          ⟨mem_range_self _,(P.side_iff f w).mpr ((table w).mpr hw).1,
            (P.side_iff g w).mpr ((table w).mpr hw).2⟩
        rintro (rfl|hx)
        · exact hit _ (Or.inl rfl)
        · rw [mem_singleton_iff] at hx
          rw [hx]
          exact hit _ (Or.inr rfl)
    rw [gen,convexHull_pair] at eq
    exact ⟨ne,eq ▸ ex⟩
  · rintro ⟨ne,ex⟩
    obtain ⟨a,b⟩ := P.walk (convex_segment _ _) ex (left_mem_segment _ _ _)
      (right_mem_segment _ _ _)
    have endpt (w : Corner) (hw : p w ∈ segment ℝ (p u) (p v)) : u = w ∨ v = w :=
      ((mem_extremePoints_iff_forall_segment.mp (P.extreme_vertex w)).2
        (p u) (mem_body _ _) (p v) (mem_body _ _) hw).imp (fun e => P.inj e) (fun e => P.inj e)
    exact adj_steps u v ne (endpt _ a) (endpt _ b)

def cell : HexCell where
  corner := p
  injective := P.inj
  body := body p
  hull := rfl
  closed := (finite_range p).isCompact_convexHull.isClosed
  extreme := P.extreme_vertex
  edges := P.edge_iff
  face_walk := fun _ cv ex _ _ hu hv => P.walk cv ex hu hv

include P in
theorem contained {S : Set X} (hs : ProperFace (body p) S) :
    ∃ f, S ⊆ sideBody p f := by
  by_contra hn
  obtain ⟨non,ne,cv,ex⟩ := hs
  have missing (f : Fin 6) : ∃ v, p v ∈ S ∧ ¬ On f v := by
    by_contra bad
    apply hn
    refine ⟨f,?_⟩
    rw [PyramidFaces.generated_by_vertices cv ex]
    apply convexHull_min _ (side_convex p f)
    rintro _ ⟨⟨v,rfl⟩,hv⟩
    exact (P.side_iff f v).mpr (by_contra (fun h => bad ⟨v,hv,h⟩))
  have step (u : Corner) (i : Fin 3) (hu : p u ∈ S) : p (flip u i) ∈ S := by
    obtain ⟨v,hv,h⟩ := missing (wall u i)
    exact P.neighbor cv ex hu hv h
  obtain ⟨u,hu⟩ := P.cell.corner_in ex non
  apply ne
  refine Subset.antisymm ex.1 (convexHull_min ?_ cv)
  rintro _ ⟨v,rfl⟩
  exact all_steps step (u := u) hu v

include P in
theorem side_proper (f : Fin 6) : ProperFace (body p) (sideBody p f) := by
  refine ⟨⟨_,side_mem p f 0⟩,?_,side_convex p f,P.side_extreme f⟩
  intro eq
  obtain ⟨u,hu⟩ := (by decide : ∀ f, ∃ u, ¬ On f u) f
  exact hu ((P.side_iff f u).mp (eq.symm ▸ mem_body p u))

include P in
theorem side_facet (f : Fin 6) : Facet (body p) (sideBody p f) := by
  refine ⟨P.side_proper f,?_⟩
  intro S hs sub
  obtain ⟨g,hg⟩ := P.contained hs
  obtain rfl := P.side_order (sub.trans hg)
  exact Subset.antisymm sub hg

include P in
theorem facet_iff (S : Set X) :
    Facet (body p) S ↔ ∃ f, sideBody p f = S := by
  constructor
  · intro h
    obtain ⟨f,sub⟩ := P.contained h.1
    exact ⟨f,(h.2 _ (P.side_proper f) sub).symm⟩
  · rintro ⟨f,rfl⟩
    exact P.side_facet f

#print axioms walk
#print axioms edge_iff
#print axioms cell
#print axioms contained
#print axioms side_proper
#print axioms side_facet
#print axioms facet_iff
end Planes
end PolyHex.HexSupport
