import Prescribed

/-!
# Making a finite incidence table from facet pairs

Give each six-faced cell its six individual quadrilaterals. For an
exterior quadrilateral there must be exactly one local occurrence. Every
other occurrence must have a unique distinct mate with the same geometric
body. We assign global identifiers to the internal faces and derive the
incidence counts. Equalities concern sets of points, with no choice of
orientation or tolerance.
-/
namespace PolyHex.Prescribed.Pairing
open Set Cubical Necessity
variable {H I F q : ℕ} {K : Set X}
abbrev Place (H : ℕ) := Fin H × Fin 6

private theorem delta : ∀ i j : Fin H, hit i j = if i = j then 1 else 0 := by
  induction H with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i j
    refine index_cases ?_ ?_ i
    · refine index_cases ?_ ?_ j
      · rw [if_pos rfl]; rfl
      · intro a
        rw [if_neg (show first n ≠ a.succ from fun he => (Nat.succ_ne_zero _)
          (congrArg Fin.val he.symm))]
        rfl
    · intro a
      refine index_cases ?_ ?_ j
      · rw [if_neg (show a.succ ≠ first n from fun he => (Nat.succ_ne_zero _)
          (congrArg Fin.val he))]
        rfl
      · intro b
        simp only [Fin.succ_inj]
        exact ih a b

private def unitAt (a : Place H) (i : Fin H) (k : Fin 6) : ℕ :=
  if (i,k) = a then 1 else 0

private theorem unit_count (a : Place H) :
    countSum (fun i => countSum (unitAt a i)) = 1 := by
  obtain ⟨j,r⟩ := a
  refine (count_congr _ (hit j) ?_).trans (one_hit _)
  intro i
  by_cases h : j = i
  · subst i
    rw [delta,if_pos rfl]
    refine (count_congr _ (hit r) ?_).trans (one_hit _)
    intro k
    simp only [unitAt, Prod.mk.injEq, true_and,delta,eq_comm]
  · rw [delta,if_neg h]
    refine (count_congr _ _ ?_).trans (count_zero 6)
    intro k
    exact if_neg (fun eq => h (congrArg Prod.fst eq.symm))

theorem count_single {s : Fin H → Fin 6 → Fin I} {j : Fin I} {a : Place H}
    (h : ∀ i k, s i k = j ↔ (i,k) = a) : occurrences s j = 1 := by
  refine Eq.trans ?_ (unit_count a)
  exact count_congr _ _ fun i => count_congr _ _ fun k => by simp only [delta,h,unitAt]

theorem count_pair {s : Fin H → Fin 6 → Fin I} {j : Fin I} {a b : Place H}
    (ne : a ≠ b) (h : ∀ i k, s i k = j ↔ (i,k) = a ∨ (i,k) = b) :
    occurrences s j = 2 := by
  let u := fun i k => unitAt a i k + unitAt b i k
  have step (i) : countSum (fun k => hit (s i k) j) =
      countSum (unitAt a i) + countSum (unitAt b i) := by
    refine (count_congr _ (u i) ?_).trans (count_add _ _)
    intro k
    simp only [delta,h]
    by_cases ha : (i,k) = a
    · simp [u,unitAt,ha,ne]
    · simp [u,unitAt,ha]
  unfold occurrences
  rw [count_congr _ _ step,count_add,unit_count,unit_count]

structure Mates (Q : Grid K F q) (side : Place H → Quad) : Prop where
  outer : ∀ f, ∃! p, (side p).body = (Q.quad f).body
  inner : ∀ p, (∀ f, (side p).body ≠ (Q.quad f).body) →
    ∃! r, r ≠ p ∧ (side r).body = (side p).body

structure Table (Q : Grid K F q) (side : Place H → Quad) where
  I : ℕ
  face : Fin (I+F) → Quad
  ids : Function.Injective (fun i => (face i).body)
  inc : FacetIncidences H I F
  names : ∀ i k, (face (inc.slot i k)).body = (side (i,k)).body
  boundary : ∀ f, (face (Fin.natAdd I f)).body = (Q.quad f).body

variable {Q : Grid K F q} {side : Place H → Quad}

theorem enumerate (h : Mates Q side) : Nonempty (Table Q side) := by
  classical
  let interiorFaces : Set (Set X) := {S |
    (∃ p, (side p).body = S) ∧ (∀ f, S ≠ (Q.quad f).body)}
  have finite : interiorFaces.Finite :=
    (finite_range (fun p => (side p).body)).subset (fun _ hx => hx.1)
  letI := finite.to_subtype
  obtain ⟨I,⟨E⟩⟩ := Finite.exists_equiv_fin ↥interiorFaces
  have rep (i : Fin I) : ∃ p, (side p).body = (E.symm i).val := (E.symm i).property.1
  choose a ha using rep
  let face : Fin (I+F) → Quad :=
    Fin.addCases (motive := fun _ => Quad) (fun i => side (a i)) Q.quad
  have left (i : Fin I) : (face (Fin.castAdd F i)).body = (E.symm i).val := by
    rw [show face (Fin.castAdd F i) = side (a i) from Fin.addCases_left i,ha]
  have right (f : Fin F) : (face (Fin.natAdd I f)).body = (Q.quad f).body := by
    rw [show face (Fin.natAdd I f) = Q.quad f from Fin.addCases_right f]
  have ids : Function.Injective (fun j => (face j).body) := by
    intro i j
    refine Fin.addCases ?_ ?_ i <;> intro k <;> refine Fin.addCases ?_ ?_ j <;> intro r eq <;> dsimp only at eq
    · rw [left,left] at eq
      exact congrArg (Fin.castAdd F) (E.symm.injective (Subtype.ext eq))
    · rw [left,right] at eq
      exact ((E.symm k).property.2 r eq).elim
    · rw [right,left] at eq
      exact ((E.symm r).property.2 k eq.symm).elim
    · rw [right,right] at eq
      exact congrArg (Fin.natAdd I) (Q.unique eq)
  have name (p) : ∃ j, (face j).body = (side p).body := by
    by_cases out : ∃ f, (side p).body = (Q.quad f).body
    · obtain ⟨f,hf⟩ := out
      exact ⟨_,(right f).trans hf.symm⟩
    · let S : ↥interiorFaces := ⟨(side p).body,⟨p,rfl⟩,fun f eq => out ⟨f,eq⟩⟩
      exact ⟨_,(left (E S)).trans (congrArg Subtype.val (E.symm_apply_apply S))⟩
  choose num hn using name
  let s := fun i k => num (i,k)
  have eq_name (i k j) : s i k = j ↔ (side (i,k)).body = (face j).body :=
    ⟨fun he => (hn _).symm.trans (congrArg (fun t => (face t).body) he),
      fun he => ids ((hn _).trans he)⟩
  refine ⟨⟨I,face,ids,⟨s,?_⟩,fun i k => hn (i,k),right⟩⟩
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [if_pos (Fin.castAdd_lt F i)]
    have internal (f) : (side (a i)).body ≠ (Q.quad f).body := by
      rw [ha]; exact (E.symm i).property.2 f
    obtain ⟨b,⟨ne,eq⟩,uniq⟩ := h.inner _ internal
    apply count_pair ne.symm
    intro c k
    rw [eq_name,left,← ha]
    constructor
    · intro same
      by_cases u : (c,k) = a i
      · exact Or.inl u
      · exact Or.inr (uniq _ ⟨u,same⟩)
    · rintro (e|e)
      · rw [e]
      · rw [e]; exact eq
  · intro f
    rw [if_neg (show ¬ (Fin.natAdd I f).val < I from Nat.not_lt.mpr (Nat.le_add_right I f.val))]
    obtain ⟨p,hp,uniq⟩ := h.outer f
    apply count_single (a:=p)
    intro c k
    rw [eq_name,right]
    exact ⟨fun he => uniq _ he, fun he => he.symm ▸ hp⟩

#print axioms count_single
#print axioms count_pair
#print axioms enumerate

end PolyHex.Prescribed.Pairing
