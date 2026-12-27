import PassageBatch
import WindowIsolation

/-!
# Closed contacts across distinct parents

The terminal frustum at a boundary quadrangle can meet a remote one
along an original edge or vertex. All other nonempty cross-parent
contacts are complete openings. There is no global embedding hypothesis
on the routes.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained.RouteMarks.Openings
variable {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)
variable {u v : p.Part R.split} {c d : SolidHex} {x : X}

theorem classify (src : O.Contact u c) (sub : c.cell.body ⊆ p.piece R.split u)
    (ne : u ≠ v) (hx : x ∈ c.cell.body) (hit : x ∈ p.piece R.split v) :
    (∃ f, R.owner (R.leaf f) = u ∧ x ∈ (Q.quad f).body ∧
      Facet c.cell.body (Q.quad f).body ∧
      c.cell.body ∩ p.piece R.split v ⊆ (Q.quad f).body) ∨
    (∃ W, O.Window u v W ∧ x ∈ W ∧ Facet c.cell.body W ∧
      c.cell.body ∩ p.piece R.split v = W) := by
  have skin {y : X} (a : y ∈ c.cell.body) (b : y ∈ p.piece R.split v) :
      y ∈ c.cell.body ∩ frontier (p.piece R.split u) :=
    ⟨a,subset_closure (sub a),fun inside => ne (p.piece_private R.split u y inside v b).symm⟩
  rcases src with ⟨f,own,eq,fac⟩|outer
  · exact Or.inl ⟨f,own,eq.subset (skin hx hit),fac,fun _ h => eq.subset (skin h.1 h.2)⟩
  have cap {y : X} (a : y ∈ c.cell.body) (b : y ∈ p.piece R.split v) :
      ∃ W, O.Window u v W ∧ y ∈ W ∧ Facet c.cell.body W := by
    obtain ⟨j,C,tr,mem,fc⟩ := outer y (skin a b)
    have w : O.Window u j (C none) := ⟨C,tr,rfl⟩
    obtain rfl := O.window_owner w mem b ne
    exact ⟨_,w,mem,fc⟩
  obtain ⟨W,w,mem,fac⟩ := cap hx hit
  refine Or.inr ⟨W,w,mem,fac,Subset.antisymm ?_
    (subset_inter fac.1.2.2.2.1 ((O.window_sub w).trans inter_subset_right))⟩
  rintro y ⟨hy,hv⟩
  obtain ⟨V,w',hm,_⟩ := cap hy hv
  exact (O.window_unique w' w).subset hm

theorem crossing_kind (a : O.Contact u c) (b : O.Contact v d)
    (su : c.cell.body ⊆ p.piece R.split u) (sv : d.cell.body ⊆ p.piece R.split v)
    (ne : u ≠ v) (hit : (c.cell.body ∩ d.cell.body).Nonempty) :
    (∃ f g, R.owner (R.leaf f) = u ∧ R.owner (R.leaf g) = v ∧
      Facet c.cell.body (Q.quad f).body ∧ Facet d.cell.body (Q.quad g).body ∧
      c.cell.body ∩ d.cell.body = (Q.quad f).body ∩ (Q.quad g).body) ∨
    (∃ W, O.Window u v W ∧ Facet c.cell.body W ∧ Facet d.cell.body W ∧
      c.cell.body ∩ d.cell.body = W) := by
  obtain ⟨y,hc,hd⟩ := hit
  rcases O.classify a su ne hc (sv hd) with ⟨f,of',hf,ff,sf⟩|⟨W,w,hw,fw,ew⟩ <;>
    rcases O.classify b sv ne.symm hd (su hc) with ⟨g,og,hg,fg,sg⟩|⟨V,t,ht,ft,_⟩
  · refine Or.inl ⟨f,g,of',og,ff,fg,Subset.antisymm ?_
      (inter_subset_inter ff.1.2.2.2.1 fg.1.2.2.2.1)⟩
    exact fun _ h => ⟨sf ⟨h.1,sv h.2⟩,sg ⟨h.2,su h.1⟩⟩
  · exact (disjoint_left.mp (O.window_skin t) ht ((Q.skin y).mpr ⟨f,hf⟩)).elim
  · exact (disjoint_left.mp (O.window_skin w) hw ((Q.skin y).mpr ⟨g,hg⟩)).elim
  · obtain rfl := O.window_unique w (O.window_symm t)
    exact Or.inr ⟨_,w,fw,ft,Subset.antisymm (fun _ h => ew.subset ⟨h.1,sv h.2⟩)
      (subset_inter fw.1.2.2.2.1 ft.1.2.2.2.1)⟩

theorem cross_meet (a : O.Contact u c) (b : O.Contact v d)
    (su : c.cell.body ⊆ p.piece R.split u) (sv : d.cell.body ⊆ p.piece R.split v)
    (ne : u ≠ v) :
    IsExtreme ℝ c.cell.body (c.cell.body ∩ d.cell.body) := by
  by_cases hit : (c.cell.body ∩ d.cell.body).Nonempty
  · rcases O.crossing_kind a b su sv ne hit with ⟨f,g,_,_,ff,_,eq⟩|⟨_,_,fw,_,eq⟩
    · rw [eq]
      exact ff.1.2.2.2.trans (Q.meet f g)
    · rw [eq]
      exact fw.1.2.2.2
  · exact ⟨inter_subset_left,fun _ _ _ _ _ h => (hit ⟨_,h⟩).elim⟩

theorem contact_skin (a : O.Contact u c) (su : c.cell.body ⊆ p.piece R.split u) :
    c.cell.body ∩ frontier K = ∅ ∨
    ∃ f, R.owner (R.leaf f) = u ∧ c.cell.body ∩ frontier K = (Q.quad f).body ∧
      Facet c.cell.body (Q.quad f).body := by
  have inc : c.cell.body ∩ frontier K ⊆ c.cell.body ∩ frontier (p.piece R.split u) :=
    fun _ h => ⟨h.1,subset_closure (su h.1),
      fun hi => h.2.2 (interior_mono (p.piece_in R.split u) hi)⟩
  rcases a with ⟨f,own,eq,fac⟩|caps
  · exact Or.inr ⟨f,own,Subset.antisymm (inc.trans eq.subset)
      (fun y hy => ⟨fac.1.2.2.2.1 hy,(Q.skin y).mpr ⟨f,hy⟩⟩),fac⟩
  · left
    refine Subset.antisymm ?_ (empty_subset _)
    intro y hy
    obtain ⟨j,C,tr,mem,_⟩ := caps y (inc hy)
    exact (disjoint_left.mp (O.window_skin (u:=u) (v:=j) (W:=C none) ⟨C,tr,rfl⟩) mem hy.2).elim

#print axioms classify
#print axioms crossing_kind
#print axioms cross_meet
#print axioms contact_skin

end Retained.RouteMarks.Openings
end PolyHex.Prescribed.Peaks
