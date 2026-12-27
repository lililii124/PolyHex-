import RetainedPorts
import TransportSplit
import CenterRegions

/-!
# Marks on the inner faces of split tetrahedra

Each retained incidence keeps its full outer facet. At degree four
the two children belonging to a matched pair share an inner facet.
The mark on that facet is determined by either orientation of the pair.
-/
namespace PolyHex.Prescribed.Peaks.Retained
open Set Cubical
noncomputable section

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  (R : p.Retained s) (i : p.Leftover)

def outer (a : R.Next (.inr i)) : Set X :=
  p.chunk i ∩ p.region a.val

def inner (a : R.Next (.inr i)) : Set X :=
  p.piece R.split (p.part R.split (.inr i) (R.slot i a)) ∩
  p.piece R.split (p.part R.split (.inr i) (R.slot i (R.mate i a)))

theorem outer_facet (a : R.Next (.inr i)) :
    Facet (p.piece R.split (p.part R.split (.inr i) (R.slot i a))) (R.outer i a) := by
  rw [outer,← R.slot_eq i a]
  exact p.port_facet R.split i _

theorem inner_mate (a : R.Next (.inr i)) : R.inner i (R.mate i a) = R.inner i a := by
  rw [inner,inner,R.mate_mate,inter_comm]

theorem inner_facets (h : R.split i) (a : R.Next (.inr i)) :
    Facet (p.piece R.split (p.part R.split (.inr i) (R.slot i a))) (R.inner i a) ∧
    Facet (p.piece R.split (p.part R.split (.inr i) (R.slot i (R.mate i a)))) (R.inner i a) :=
  p.port_inner R.split h ((R.slot_injective i).ne (R.mate_ne i a).symm)

theorem inner_ne (h : R.split i) (a : R.Next (.inr i)) : R.outer i a ≠ R.inner i a := by
  let w := r.vertices i.val
  have ind := r.independent i.val
  have on_inner : CenterSplit.center w ∈ R.inner i a := by
    rw [inner,p.port_split R.split h,p.port_split R.split h]
    exact ⟨subset_convexHull ℝ _ ⟨0,rfl⟩,subset_convexHull ℝ _ ⟨0,rfl⟩⟩
  rw [outer,← R.slot_eq i a]
  exact fun eq => CenterSplit.miss ind (CenterSplit.center_mem ind) _ (eq.symm.subset on_inner)

private theorem lift_incidence {w : Fin 4 → X} {a b : Fin 4} {A B C : Set X}
    (hw : AffineIndependent ℝ w) (ne : a ≠ b)
    (ea : opposite w a = A) (eb : opposite w b = B)
    (ec : Tet (insertTet w (CenterSplit.center w) a) ∩
      Tet (insertTet w (CenterSplit.center w) b) = C)
    {x : Mark A} {y : Mark B} (h : PairedMark x y) :
    ∃! u : Mark C, PairedMark x u ∧ PairedMark u y := by
  subst A B C
  exact CenterSplit.lift_mark hw (CenterSplit.center_mem hw) ne h

private theorem same_lift {A B C D : Set X} {x : Mark A} {y : Mark B}
    (h : ∃! u : Mark C, PairedMark x u ∧ PairedMark u y)
    (eq : D = C) {u : Mark C} {v : Mark D}
    (hu : PairedMark x u ∧ PairedMark u y)
    (hv : PairedMark x v ∧ PairedMark v y) : v.val = u.val := by
  subst D
  exact congrArg Subtype.val (h.unique hv hu)

/-- The internal marks agree across both children of every chosen pair. -/
theorem split_marks (h : R.split i) (m : ∀ a : R.Next (.inr i), Mark (R.outer i a))
    (coherent : ∀ a, PairedMark (m a) (m (R.mate i a))) :
    ∃ n : ∀ a : R.Next (.inr i), Mark (R.inner i a),
      (∀ a, PairedMark (m a) (n a)) ∧
      (∀ a, (n (R.mate i a)).val = (n a).val) := by
  have unique (a : R.Next (.inr i)) :
      ∃! u : Mark (R.inner i a), PairedMark (m a) u ∧ PairedMark u (m (R.mate i a)) := by
    refine lift_incidence (r.independent i.val) ((R.slot_injective i).ne (R.mate_ne i a).symm)
      (R.slot_eq i a) (R.slot_eq i (R.mate i a)) ?_ (coherent a)
    rw [inner,p.port_split R.split h,p.port_split R.split h]
  choose n ok using fun a => (unique a).exists
  refine ⟨n,fun a => (ok a).1,?_⟩
  intro a
  refine same_lift (unique a) (R.inner_mate i a) (ok a) ⟨?_,(ok (R.mate i a)).1.symm⟩
  have reverse := (ok (R.mate i a)).2.symm
  rwa [R.mate_mate] at reverse

#print axioms outer
#print axioms inner
#print axioms outer_facet
#print axioms inner_mate
#print axioms inner_facets
#print axioms inner_ne
#print axioms split_marks

end
end PolyHex.Prescribed.Peaks.Retained
