import LowerHull
import LiftFaces
import NoncollinearSites

/-!
# The lower triangles visible from the deleted point

At the deleted vertex of height zero a selected lower support must have
strictly positive value. The last point along each ray has its own
support through height zero. Comparing the two excludes overshoot and
proves coverage up to the last point by closedness.
-/
namespace PolyHex.Prescribed.PlanarFan
open Set Cubical
variable {I : Type} (P : PlanarFan I) {h : X → ℝ} {t : Fin 3 → X}

theorem span_frame : range P.frame ⊆ affineSpan ℝ P.tips := by
  have m : P.v ∈ affineSpan ℝ P.tips := convexHull_subset_affineSpan _ (P.fan_tips P.self)
  intro x hx
  by_cases e : x = P.v
  · exact e.symm ▸ m
  obtain ⟨r,⟨hr,i,hit⟩,_⟩ := P.ray_exit (subset_convexHull ℝ _ hx) e
  have p := convexHull_subset_affineSpan _ (P.fan_tips (P.base_sub i hit))
  have q := (affineSpan ℝ P.tips).smul_vsub_vadd_mem r⁻¹ p m m
  simpa only [vsub_eq_sub,vadd_eq_add,Cone.ray,add_sub_cancel_left,
    inv_smul_smul₀ hr.ne',sub_add_cancel] using q

theorem full : ¬ Collinear ℝ P.tips :=
  fun c => (collinear_iff_not_affineIndependent.mp
    (collinear_of_span c P.span_frame)) P.independent

def chosen (h : X → ℝ) : Set (Fin 3 → X) :=
  {s | ∃ f, Lower P.tips h s f ∧ 0 < f P.v}

theorem chosen_finite (h) : (P.chosen h).Finite := by
  refine (Set.Finite.pi' (t:=fun _ : Fin 3 => P.tips) (fun _ => P.tips_finite)).subset ?_
  rintro s ⟨f,l,_⟩ i
  exact l.2.1 (mem_range_self i)

theorem chosen_inside (g : P.Guard h) (gen : Generic P.tips h) (s : t ∈ P.chosen h) :
    Tri t ⊆ P.S := by
  obtain ⟨f,l,pos⟩ := s
  have a := l.support gen
  intro x hx
  by_cases e : x = P.v
  · exact e.symm ▸ P.self
  have pl : x ∈ Tri P.frame :=
    convexHull_min (l.2.1.trans P.tips_planar) (convex_convexHull ℝ _) hx
  obtain ⟨r,⟨hr,i,hit⟩,_⟩ := P.ray_exit pl e
  apply (P.before_exit hr ⟨i,hit⟩).mpr
  by_contra! small
  obtain ⟨u,b,zero⟩ := P.base_support g i ⟨_,hit⟩
  have seg : Cone.ray P.v (x-P.v) r ∈ openSegment ℝ P.v x :=
    ⟨1-r,r,sub_pos.mpr small,hr,sub_add_cancel _ _,(Cone.ray_eq _ _ _).symm⟩
  have lt := strict_mix (show u P.v < f P.v by rw [zero]; exact pos)
    (a.dominates b x hx) seg
  exact not_le_of_gt lt (b.dominates a _ hit)

theorem cover_short (g : P.Guard h) (gen : Generic P.tips h) (i : I)
    {y} (hy : y ∈ P.B i) {x} (seg : x ∈ openSegment ℝ P.v y) :
    ∃ t ∈ P.chosen h, x ∈ Tri t := by
  have hx := P.star _ (P.base_sub i hy) (openSegment_subset_segment ℝ _ _ seg)
  obtain ⟨t,f,l,xf⟩ := lower_cover P.tips_finite P.full h gen (P.fan_tips hx)
  have a := l.support gen
  obtain ⟨u,b,zero⟩ := P.base_support g i ⟨_,hy⟩
  refine ⟨t,⟨f,l,?_⟩,xf⟩
  have miss : x ∉ P.B i := fun xb => P.last i x xb y (P.base_sub i hy) seg
  have lt := a.strict b xf miss
  by_contra! small
  have le : x ∈ {z | f z ≤ u z} :=
    (compare_convex f u).openSegment_subset (show f P.v ≤ u P.v by rw [zero]; exact small)
      (b.dominates a y hy) seg
  exact not_le_of_gt lt le

theorem chosen_cover (g : P.Guard h) (gen : Generic P.tips h) (x : X) :
    x ∈ P.S ↔ ∃ t ∈ P.chosen h, x ∈ Tri t := by
  constructor
  · intro hx
    obtain ⟨i,y,hy,seg⟩ : ∃ i, ∃ y ∈ P.B i, x ∈ segment ℝ P.v y := by
      by_cases eq : x = P.v
      · obtain ⟨y,_,⟨i,hi⟩,_⟩ := P.opposite_exits
        exact ⟨i,y,hi,eq.symm ▸ left_mem_segment ℝ P.v y⟩
      · obtain ⟨y,⟨⟨i,hi⟩,s⟩,_⟩ := P.tip hx eq
        exact ⟨i,y,hi,s⟩
    have closed : IsClosed (⋃ t ∈ P.chosen h, Tri t) :=
      (P.chosen_finite h).isClosed_biUnion (fun t _ => (finite_range t).isClosed_convexHull)
    have sub : openSegment ℝ P.v y ⊆ ⋃ t ∈ P.chosen h, Tri t :=
      fun _ hit => by
        obtain ⟨t,ht,pt⟩ := P.cover_short g gen i hy hit
        exact mem_iUnion₂.mpr ⟨t,ht,pt⟩
    obtain ⟨t,ht,pt⟩ := mem_iUnion₂.mp
      (closure_minimal sub closed (segment_subset_closure_openSegment seg))
    exact ⟨t,ht,pt⟩
  · rintro ⟨t,hc,hx⟩
    exact P.chosen_inside g gen hc hx

theorem chosen_contact (gen : Generic P.tips h) {r} (s : t ∈ P.chosen h)
    (w : r ∈ P.chosen h) : IsExtreme ℝ (Tri t) (Tri t ∩ Tri r) := by
  obtain ⟨_,l,_⟩ := s
  obtain ⟨_,k,_⟩ := w
  exact (l.support gen).contact (k.support gen)

/-- An interior point of each old segment lies in a selected triangle.
    Extremality forces both endpoints into that very same triangle. -/
theorem chosen_rim (g : P.Guard h) (gen : Generic P.tips h) (i)
    (ne : (P.B i).Nonempty) : ∃ t ∈ P.chosen h, IsExtreme ℝ (Tri t) (P.B i) := by
  obtain ⟨x,_,y,_,eq⟩ := P.base_segment i ne
  let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have line : z ∈ openSegment ℝ x y := ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩
  have hit : z ∈ P.B i := eq.symm.subset (openSegment_subset_segment ℝ x y line)
  obtain ⟨t,s,hz⟩ := (P.chosen_cover g gen z).mp (P.base_sub i hit)
  refine ⟨t,s,?_⟩
  obtain ⟨_,l,_⟩ := s
  obtain ⟨_,b,_⟩ := P.base_support g i ne
  have a := l.support gen
  have ends := (b.contact a).2 (eq.symm.subset (left_mem_segment ℝ x y))
    (eq.symm.subset (right_mem_segment ℝ x y)) ⟨hit,hz⟩ line
  have sub := eq.subset.trans (a.convex.segment_subset ends.1.2 ends.2.2)
  have face := a.contact b
  rw [inter_eq_self_of_subset_right sub] at face
  exact face

#print axioms span_frame
#print axioms full
#print axioms chosen_finite
#print axioms chosen_inside
#print axioms cover_short
#print axioms chosen_cover
#print axioms chosen_contact
#print axioms chosen_rim

end PolyHex.Prescribed.PlanarFan
