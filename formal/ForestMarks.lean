import ForestWalk
import FacetTransport

/-!
# Coherent vertex marks on every matched forest path

Each oriented edge pulls a mark back from its terminal tip. We first
make this construction for both orientations. A fixed order on tips
then chooses one orientation consistently along an entire path.
-/
namespace PolyHex.Forest.Track
open PolyHex.Prescribed PolyHex.Cubical Set

variable {D V : Type} [Finite D] (t : Track D V) (S : D → Set X)
noncomputable section

private def identify {A B : Set X} (h : A = B) : Mark A ≃ Mark B :=
  (Equiv.refl X).subtypeEquiv (fun x => by rw [h]; rfl)

private theorem identify_val {A B : Set X} (h : A = B) (x : Mark A) :
    (identify h x).val = x.val := rfl

variable (sameFace : ∀ d, S (t.rev d) = S d)
  (turnMap : ∀ d, t.turn d ≠ d → Mark (S (t.turn d)) ≃ Mark (S d))

open scoped Classical in
private def pull (d : D) : Mark (S (t.finish d)) ≃ Mark (S d) :=
  if h : t.turn (t.rev d) = t.rev d then
    identify ((congrArg S (t.stop d h)).trans (sameFace d))
  else
    (((identify (congrArg S (t.next d h))).trans
      (pull (t.turn (t.rev d)))).trans (turnMap (t.rev d) h)).trans (identify (sameFace d))
termination_by t.rank d
decreasing_by exact t.decrease d h

variable (allowed : D → X → Prop)
  (ends : ∀ d e, t.turn d = d → t.turn e = e → d ≠ e →
    ∀ g : Mark (S d) ≃ Mark (S e), ∃ x, allowed d x.val ∧ allowed e (g x).val)

include ends in
private theorem tip_choice (d : D) (h : t.turn d = d) :
    ∃ x : Mark (S d), allowed d x.val ∧
      ∀ e, t.turn e = e → t.finish e = d →
        ∀ y : Mark (S (t.finish e)), y.val = x.val →
          allowed e (pull t S sameFace turnMap e y).val := by
  obtain ⟨u,hu,hu'⟩ := ends _ _ (t.tip (t.finish d)) (t.tip d) (t.no_return _)
    (pull t S sameFace turnMap (t.finish d))
  let x := identify (congrArg S (t.return_tip d h)) u
  refine ⟨x,?_,?_⟩
  · change allowed d u.val
    exact (congrArg (fun e => allowed e u.val) (t.return_tip d h)).mp hu
  · intro e he eq y val
    have same : e = t.finish d :=
      (t.return_tip e he).symm.trans (congrArg t.finish eq)
    subst e
    have yu : y = u := Subtype.ext val
    rw [yu]
    exact hu'

include ends sameFace in
private theorem waves
    (pair : ∀ d h x, PairedMark (turnMap d h x) x) :
    ∃ w : ∀ d, Mark (S d),
      (∀ d, t.turn d = d → allowed d (w d).val) ∧
      (∀ d, t.turn (t.rev d) = t.rev d → allowed (t.rev d) (w d).val) ∧
      (∀ d, t.turn d ≠ d →
        (w (t.rev d)).val = (w (t.turn d)).val ∨
        ((w (t.rev d)).val ∉ S (t.turn d) ∧ (w (t.turn d)).val ∉ S d)) := by
  choose pick ok using tip_choice t S sameFace turnMap allowed ends
  let w := fun d => pull t S sameFace turnMap d (pick _ (t.tip d))
  have sync {d e : D} (eq : d = e) (a : t.turn d = d) (b : t.turn e = e) :
      identify (congrArg S eq) (pick d a) = pick e b := by
    subst e
    exact Subtype.ext rfl
  have step (d e : D) (rev : t.rev d = e) (h : t.turn e ≠ e) :
      (w d).val = (turnMap e h (w (t.turn e))).val := by
    subst e
    unfold w
    rw [pull,dif_neg h]
    simp only [Equiv.trans_apply,identify_val]
    rw [sync (t.next d h) (t.tip d) (t.tip _)]
  refine ⟨w,fun d h => (ok _ (t.tip d)).2 d h rfl _ rfl,?_,?_⟩
  · intro d h
    have eq : (w d).val = (pick _ (t.tip d)).val := by
      unfold w
      rw [pull,dif_pos h,identify_val]
    rw [eq]
    exact (congrArg (fun e => allowed e (pick _ (t.tip d)).val) (t.stop d h)).mp
      (ok _ (t.tip d)).1
  · intro d h
    rw [step (t.rev d) d (t.back d) h]
    exact pair _ h _

private theorem orientation :
    ∃ go : D → Prop, (∀ d, go (t.rev d) ↔ ¬ go d) ∧
      (∀ d, t.turn d ≠ d → (go (t.turn d) ↔ ¬ go d)) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin D
  let go := fun d => e (t.finish d) < e (t.finish (t.rev d))
  have reverse (d) : go (t.rev d) ↔ ¬ go d := by
    unfold go
    rw [t.back,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (e.injective.ne (t.opposite d).symm)⟩
  refine ⟨go,reverse,?_⟩
  intro d h
  have ne : t.turn (t.turn d) ≠ t.turn d :=
    fun eq => h (t.paired.injective eq)
  rw [← reverse d]
  unfold go
  rw [t.back,t.along_turn (t.turn d) ne,t.paired,t.along_turn d h]

/-- Choose one physical mark per selected face. The choices agree on
    reversed darts, obey the tetrahedral turning rule and meet all
    terminal restrictions. No enumeration of individual paths is needed. -/
theorem coherent_marks (sameFace : ∀ d, S (t.rev d) = S d)
    (turnFace : ∀ d, t.turn d ≠ d → ∃ v, AffineIndependent ℝ v ∧
      Facet (Tet v) (S d) ∧ Facet (Tet v) (S (t.turn d)))
    (allowed : D → X → Prop)
    (ends : ∀ d e, t.turn d = d → t.turn e = e → d ≠ e →
      ∀ g : Mark (S d) ≃ Mark (S e), ∃ x, allowed d x.val ∧ allowed e (g x).val) :
    ∃ m : ∀ d, Mark (S d),
      (∀ d, (m (t.rev d)).val = (m d).val) ∧
      (∀ d, t.turn d ≠ d → PairedMark (m d) (m (t.turn d))) ∧
      (∀ d, t.turn d = d → allowed d (m d).val) := by
  classical
  have maps : ∀ d, t.turn d ≠ d → ∃ e : Mark (S (t.turn d)) ≃ Mark (S d),
      ∀ x, PairedMark (e x) x := by
    intro d h
    obtain ⟨v,hi,a,b⟩ := turnFace d h
    obtain ⟨e,ok⟩ := facet_transport hi b a
    exact ⟨e,fun x => (ok x).symm⟩
  choose e hp using maps
  obtain ⟨w,left,right,pass⟩ := waves t S sameFace e allowed ends hp
  obtain ⟨go,reverse,other⟩ := orientation t
  let m : ∀ d, Mark (S d) := fun d =>
    if go d then w d else identify (sameFace d) (w (t.rev d))
  have val (d) : (m d).val = if go d then (w d).val else (w (t.rev d)).val := by
    unfold m
    split <;> rfl
  have paired (d) (h : t.turn d ≠ d) (no : ¬go d) : PairedMark (m d) (m (t.turn d)) := by
    unfold PairedMark
    rw [val,val,if_neg no,if_pos ((other d h).mpr no)]
    exact pass d h
  refine ⟨m,?_,?_,?_⟩
  · intro d
    rw [val,val,t.back]
    by_cases hd : go d
    · rw [if_pos hd,if_neg (fun h => (reverse d).mp h hd)]
    · rw [if_neg hd,if_pos ((reverse d).mpr hd)]
  · intro d h
    by_cases hd : go d
    · have ne : t.turn (t.turn d) ≠ t.turn d := fun eq => h (t.paired.injective eq)
      have pr := (paired (t.turn d) ne (fun k => (other d h).mp k hd)).symm
      rwa [t.paired] at pr
    · exact paired d h hd
  · intro d h
    rw [val]
    by_cases hd : go d
    · rw [if_pos hd]
      exact left d h
    · rw [if_neg hd]
      have accept := right (t.rev d) (by rw [t.back,h])
      rwa [t.back] at accept

#print axioms coherent_marks
#print axioms orientation
#print axioms waves
#print axioms pull
#print axioms tip_choice
end
end PolyHex.Forest.Track
