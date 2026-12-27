import Cleanup
import StarLink
import StarCone
import PatchContact

/-!
# Retriangulation of the closed star of a boundary vertex

The local data concern only a new *surface* triangulation. No new
tetrahedra, mixed contacts, or numbering of the new grid are prescribed.
-/

namespace PolyHex.Prescribed.Refined
open Cubical Set
variable {K : Set X} {F q T n : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v : X}

/-- Keep every opposite face. On the exposed fan use only old vertices
    other than v and retain the traces of the prescribed triangles. -/
structure Retile (t : Refined Q diag T) (v : X) (n : ℕ) where
  shell : Shell (t.star v) n
  fixed : ∀ i a, t.vertices i a = v → ∃ j, Tri (shell.vertices j) = opposite (t.vertices i) a
  respect : ∀ j k, IsExtreme ℝ (Tri (shell.vertices j))
      (Tri (shell.vertices j) ∩ Q.triangle diag k)
  old : ∀ j a, (∃ i b, t.vertices i b = shell.vertices j a) ∧ shell.vertices j a ≠ v

namespace Retile
variable (p : Retile t v n) (f : p.shell.Filling)

theorem inside (i) : Tet (f.vertices i) ⊆ t.star v :=
  fun x hx => (f.cover x).mpr ⟨i,hx⟩

theorem new_trace (i k) : IsExtreme ℝ (Tet (f.vertices i))
    (Tet (f.vertices i) ∩ Q.triangle diag k) := by
  have same : Tet (f.vertices i) ∩ Q.triangle diag k =
      Tri (p.shell.vertices i) ∩ Q.triangle diag k := by
    refine Subset.antisymm ?_ (inter_subset_inter_left _ (f.base i).1.2.2.2.1)
    rintro x ⟨ht,hq⟩
    have hK := (Q.triangle_skin diag x).mpr ⟨k,hq⟩
    refine ⟨(f.back i).subset ⟨ht,subset_closure (p.inside f i ht),?_⟩,hq⟩
    exact fun h => hK.2 (interior_mono (t.star_subset v) h)
  rw [same]
  exact (f.base i).1.2.2.2.trans (p.respect i k)

include p in
theorem seam (hv : v ∈ t.Extra) (j) (hj : v ∉ Tet (t.vertices j)) :
    t.star v ∩ Tet (t.vertices j) ⊆ frontier (t.star v) := by
  intro x hx
  obtain ⟨i,a,he,hit⟩ := t.outside_link hv j hj hx
  obtain ⟨r,hr⟩ := p.fixed i a he
  exact p.shell.on_frontier r (hr.symm ▸ hit)

theorem mixed (hv : v ∈ t.Extra) (i j) (hj : v ∉ Tet (t.vertices j)) :
    IsExtreme ℝ (Tet (f.vertices i)) (Tet (f.vertices i) ∩ Tet (t.vertices j)) ∧
    IsExtreme ℝ (Tet (t.vertices j)) (Tet (t.vertices j) ∩ Tet (f.vertices i)) := by
  refine patch_exchange (T:=fun i => Tet (f.vertices i)) i f.contact ?_
  rintro x ⟨ha,hb⟩
  obtain ⟨k,a,he,hit⟩ := t.outside_link hv j hj ⟨p.inside f i ha,hb⟩
  obtain ⟨r,hr⟩ := p.fixed k a he
  have top : IsExtreme ℝ (Tet (f.vertices r)) (opposite (t.vertices k) a) := by
    rw [← hr]
    exact (f.base r).1.2.2.2
  obtain ⟨left,right⟩ := patch_restrict (t.link_facet k a).1.2.2.2 (t.contact k j) (t.contact j k)
  exact ⟨r,opposite (t.vertices k) a ∩ Tet (t.vertices j),⟨hit,hb⟩,top.trans left,right⟩

theorem different (hv : v ∈ t.Extra) (i j) (hj : v ∉ Tet (t.vertices j)) :
    Tet (f.vertices i) ≠ Tet (t.vertices j) := by
  intro eq
  have h : f.center ∈ Tet (f.vertices i) :=
    subset_convexHull ℝ _ ⟨0,rfl⟩
  exact (p.seam hv j hj ⟨interior_subset f.inside,eq.subset h⟩).2 f.inside

/- Replace the incident tetrahedra by the cones and reindex the union. -/
theorem splice_at (hv : v ∈ t.Extra) (g : p.shell.Filling) :
    ∃ U, ∃ s : Refined Q diag U, s.Extra ⊆ t.Extra \ {v} ∧ (t.Rational → s.Rational) ∧
      ∀ E, (∃ j, Tet (s.vertices j) = E) ↔
        (∃ i, Tet (g.vertices i) = E) ∨ (∃ i, v ∉ Tet (t.vertices i) ∧ Tet (t.vertices i) = E) := by
  let Out := {j : Fin T // v ∉ Tet (t.vertices j)}
  let w : (Fin n ⊕ Out) → Fin 4 → X := Sum.elim g.vertices (fun j => t.vertices j.val)
  suffices out : ∃ U, ∃ s : Refined Q diag U, s.Extra ⊆ t.Extra \ {v} ∧
      (t.Rational → s.Rational) ∧ ∀ E, (∃ j, Tet (s.vertices j) = E) ↔ ∃ i, Tet (w i) = E by
    obtain ⟨U,s,sub,rat',eq⟩ := out
    refine ⟨U,s,sub,rat',?_⟩
    intro E
    rw [eq]
    constructor
    · rintro ⟨(i|i),h⟩
      · exact Or.inl ⟨i,h⟩
      · exact Or.inr ⟨i.val,i.property,h⟩
    · rintro (⟨i,h⟩|⟨i,hi,h⟩)
      · exact ⟨.inl i,h⟩
      · exact ⟨.inr ⟨i,hi⟩,h⟩
  refine t.reindex_with v w ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (i|j)
    · exact g.independent i
    · exact t.independent j.val
  · rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (g.nodup eq)
    · exact (p.different g hv i j.val j.property eq).elim
    · exact (p.different g hv j i.val i.property eq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (t.nodup eq))
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := (t.cover x).mp hx
      by_cases hit : v ∈ Tet (t.vertices i)
      · obtain ⟨j,hj⟩ := (g.cover x).mp ⟨i,hit,hi⟩
        exact ⟨.inl j,hj⟩
      · exact ⟨.inr ⟨i,hit⟩,hi⟩
    · rintro ⟨(i|j),h⟩
      · exact t.star_subset v (p.inside g i h)
      · exact (t.cover x).mpr ⟨j.val,h⟩
  · rintro (i|i) (j|j)
    · exact g.contact i j
    · exact (p.mixed g hv i j.val j.property).1
    · exact (p.mixed g hv j i.val i.property).2
    · exact t.contact i.val j.val
  · rintro (i|i) j
    · exact p.new_trace g i j
    · exact t.trace i.val j
  · rintro (i|i) a
    · refine Fin.cases ?_ ?_ a
      · intro hk
        exact (hk.2 (interior_mono (t.star_subset v) g.inside)).elim
      · exact fun b _ => p.old i b
    · intro _
      refine ⟨⟨i.val,a,rfl⟩,fun e => i.property ?_⟩
      exact subset_convexHull ℝ _ ⟨a,e⟩
  · intro r
    rintro (i|i) a
    · exact g.rational_vertices (fun j b => by
        obtain ⟨k,c,he⟩ := (p.old j b).1
        rw [← he]
        exact r k c) i a
    · exact r i.val a

include p in
theorem splice (hv : v ∈ t.Extra) (ker : HasKernel (t.star v)) : t.Drops v := by
  obtain ⟨g⟩ := p.shell.fill (t.star_compact v) ker
  obtain ⟨U,s,sub,rat,_⟩ := p.splice_at hv g
  exact ⟨U,s,sub,rat⟩

#print axioms splice_at
#print axioms inside
#print axioms new_trace
#print axioms seam
#print axioms mixed
#print axioms different
#print axioms splice

end Retile
end PolyHex.Prescribed.Refined
