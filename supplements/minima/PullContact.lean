import PullBase

/-!
# Intersections for the pulling construction

For two parent faces, remove any chosen tip missing from the other
parent. If both tips lie in the other parent, extremality transfers to
the other side and the global choice gives the same tip. The bases can
then be compared on the same ray. This argument applies both to two
tetrahedra and to a tetrahedron and a prescribed boundary triangle.
-/
namespace PolyHex.Prescribed.Pulling
open Set Cubical
variable {S T A B V W : Set X} {o : Rule} {x z : X}

theorem Pull.inside (p : Pull o S V) : convexHull ℝ V ⊆ S := by
  induction p with
  | empty => simp
  | @step S A V cv hz ext _ _ ih =>
    exact convexHull_min (insert_subset_iff.mpr
      ⟨hz.1, (subset_convexHull ℝ V).trans (ih.trans ext.1)⟩) cv

private theorem transfer (ts : IsExtreme ℝ T (T ∩ S))
    (hz : z ∈ S.extremePoints ℝ) (ht : z ∈ T) : z ∈ T.extremePoints ℝ :=
  isExtreme_singleton.mp (ts.trans ((isExtreme_singleton.mpr hz).mono
    inter_subset_right (singleton_subset_iff.mpr ⟨ht,hz.1⟩)))

private theorem between {d : X} {s t : ℝ} (hs : 0 < s) (hlt : s < t) :
    Cone.ray z d s ∈ openSegment ℝ z (Cone.ray z d t) := by
  have ht := hs.trans hlt
  rw [openSegment_eq_image']
  exact ⟨s/t,⟨div_pos hs ht,(div_lt_one ht).mpr hlt⟩,
    by simp only [Cone.ray,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht.ne']⟩

private theorem discard (st : IsExtreme ℝ S (S ∩ T)) (cv : Convex ℝ S) (hz : z ∈ S)
    (miss : z ∉ T) (sub : convexHull ℝ V ⊆ S)
    (hx : x ∈ convexHull ℝ (insert z V)) (ht : x ∈ T) :
    x ∈ convexHull ℝ V := by
  have ne : x ≠ z := fun e => miss (e ▸ ht)
  rw [← FlagContact.cone_hull] at hx
  obtain ⟨t,ht1,hb⟩ := (Cone.mem_cone ne).mp hx
  rcases ht1.eq_or_lt with eq|lt
  · rwa [← eq,Cone.ray,one_smul,add_sub_cancel] at hb
  · have seg : x ∈ openSegment ℝ z (Cone.ray z (x-z) t) := by
      simpa only [Cone.ray,one_smul,add_sub_cancel] using
        between (z := z) (d := x-z) zero_lt_one lt
    have hS := cv.segment_subset hz (sub hb) (openSegment_subset_segment ℝ _ _ seg)
    exact (miss (st.2 hz (sub hb) ⟨hS,ht⟩ seg).1.2).elim

private theorem last (ts : IsExtreme ℝ T (T ∩ S)) (ea : IsExtreme ℝ S A)
    (cv : Convex ℝ T) (zt : z ∈ T) (miss : z ∉ A)
    {d : X} {s t : ℝ} (hs : 0 < s)
    (ha : Cone.ray z d s ∈ A) (ht : Cone.ray z d t ∈ T) : t ≤ s := by
  apply le_of_not_gt
  intro lt
  have seg := between (z := z) (d := d) hs lt
  have inside := cv.segment_subset zt ht (openSegment_subset_segment ℝ _ _ seg)
  exact miss (((FlagContact.contact_down ts IsExtreme.rfl ea).2
    zt ht ⟨inside,ha⟩ seg).1.2)

private theorem shared (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S))
    (cs : Convex ℝ S) (ct : Convex ℝ T) (zs : z ∈ S) (zt : z ∈ T)
    (ea : IsExtreme ℝ S A) (eb : IsExtreme ℝ T B) (ma : z ∉ A) (mb : z ∉ B)
    (sa : convexHull ℝ V ⊆ A) (sb : convexHull ℝ W ⊆ B) :
    convexHull ℝ (insert z V) ∩ convexHull ℝ (insert z W) ⊆
      Cone.cone z (convexHull ℝ V ∩ convexHull ℝ W) := by
  rw [← FlagContact.cone_hull,← FlagContact.cone_hull]
  rintro x ⟨hv,hw⟩
  by_cases e : x = z
  · exact e.symm ▸ Cone.apex _ _
  obtain ⟨s,hs,pa⟩ := (Cone.mem_cone e).mp hv
  obtain ⟨t,ht,pb⟩ := (Cone.mem_cone e).mp hw
  have le : t ≤ s := last ts ea ct zt ma (zero_lt_one.trans_le hs) (sa pa) (eb.1 (sb pb))
  have ge : s ≤ t := last st eb cs zs mb (zero_lt_one.trans_le ht) (sb pb) (ea.1 (sa pa))
  exact (Cone.mem_cone e).mpr ⟨s,hs,pa,(le_antisymm le ge) ▸ pb⟩

private theorem common_sub (p : Pull o S V) (q : Pull o T W)
    (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S)) :
    convexHull ℝ V ∩ convexHull ℝ W ⊆ convexHull ℝ (V ∩ W) := by
  induction p generalizing T W with
  | empty => simp
  | @step S A V cs hz ea ma a ih =>
    induction q with
    | empty => simp
    | @step T B W ct hy eb mb b jh =>
      by_cases u : o.pick S ∈ T
      · by_cases v : o.pick T ∈ S
        · have eq := o.same (transfer ts hz u) (transfer st hy v)
          rw [← eq] at mb ⊢
          refine (shared st ts cs ct hz.1 u ea eb ma mb a.inside b.inside).trans ?_
          refine (Cone.cone_mono (ih b (FlagContact.contact_down st ea eb)
            (FlagContact.contact_down ts eb ea))).trans ?_
          rw [FlagContact.cone_hull]
          exact convexHull_mono (insert_subset_iff.mpr
            ⟨⟨mem_insert _ _,mem_insert _ _⟩,inter_subset_inter (subset_insert _ _)
              (subset_insert _ _)⟩)
        · rintro x ⟨hx,hy'⟩
          have smaller := discard ts ct hy.1 v (b.inside.trans eb.1) hy'
            ((Pull.step cs hz ea ma a).inside hx)
          exact convexHull_mono (inter_subset_inter Subset.rfl (subset_insert _ _))
            (jh (FlagContact.contact_down st IsExtreme.rfl eb)
              (FlagContact.contact_down ts eb IsExtreme.rfl) ⟨hx,smaller⟩)
      · rintro x ⟨hx,hy'⟩
        have smaller := discard st cs hz.1 u (a.inside.trans ea.1) hx
          ((Pull.step ct hy eb mb b).inside hy')
        exact convexHull_mono (inter_subset_inter (subset_insert _ _) Subset.rfl)
          (ih (Pull.step ct hy eb mb b) (FlagContact.contact_down st ea IsExtreme.rfl)
            (FlagContact.contact_down ts IsExtreme.rfl ea) ⟨smaller,hy'⟩)

theorem Pull.common (p : Pull o S V) (q : Pull o T W)
    (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S)) :
    convexHull ℝ V ∩ convexHull ℝ W = convexHull ℝ (V ∩ W) :=
  Subset.antisymm (common_sub p q st ts) (subset_inter
    (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))

#print axioms Pull.inside
#print axioms Pull.common
end PolyHex.Prescribed.Pulling
