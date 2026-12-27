import CenterRegions

/-!
# Fixed exterior and finite rational generators after selective splits
-/

namespace PolyHex.Prescribed.Peaks
open Set Cubical CenterSplit Parity
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  (split : p.Leftover → Prop)

theorem piece_in (d : p.Part split) : p.piece split d ⊆ K :=
  (p.piece_sub split d).trans (p.region_sub _)

/-- A facet lying on the exterior must already have been a facet of the
    same parent before subdivision. -/
theorem original_facet (d : p.Part split) {S : Set X}
    (face : Facet (p.piece split d) S) (skin : S ⊆ frontier K) :
    Facet (p.region d.val.1) S := by
  rcases p.piece_cases split d with eq|⟨i,ei,_,eq⟩
  · exact eq ▸ face
  rw [eq] at face
  rw [ei]
  have ind := r.independent i.val
  have c := center_mem ind
  have sub : Tet (r.vertices i.val) ⊆ K := p.region_sub (.inr i)
  have hit : S ⊆ opposite (r.vertices i.val) d.val.2 := by
    intro x hx
    have hx' := face.1.2.2.2.1 hx
    exact (CenterSplit.trace ind c d.val.2).subset
      ⟨hx',subset_closure (CenterSplit.subset ind c d.val.2 hx'),
      fun inside => (skin hx).2 (interior_mono sub inside)⟩
  rw [face.2 _ (outer ind c d.val.2).1 hit]
  exact opposite_facet ind d.val.2

theorem piece_skin (S : Set X) :
    ((∃ d, Facet (p.piece split d) S) ∧ S ⊆ frontier K) ↔
      ∃ f, S = (Q.quad f).body := by
  constructor
  · rintro ⟨⟨d,fac⟩,skin⟩
    exact (p.exact_skin S).mp ⟨⟨_,p.original_facet split d fac skin⟩,skin⟩
  · rintro ⟨f,rfl⟩
    refine ⟨⟨p.part split (.inl f) 0,?_⟩,fun x hx => (Q.skin x).mpr ⟨f,hx⟩⟩
    rw [p.peak_piece]
    exact p.base_facet (mem_univ f)

def piece_points (d : p.Part split) : Set X :=
  Sum.elim (fun f => insert (z f) (range (Q.quad f).v))
    (fun i => range (p.port_vertices split i d.val.2)) d.val.1

theorem piece_finite (d : p.Part split) : (p.piece_points split d).Finite := by
  rcases d with ⟨⟨f|i,a⟩,h⟩
  · exact (finite_range _).insert _
  · exact finite_range _

theorem piece_hull (d : p.Part split) :
    p.piece split d = convexHull ℝ (p.piece_points split d) := by
  rcases d with ⟨⟨f|i,a⟩,h⟩
  · exact PyramidFaces.insert_hull (z f) (range (Q.quad f).v)
  · rfl

theorem piece_points_rat (hq : Q.Rational) (hr : r.Rational) (d : p.Part split) :
    ∀ x ∈ p.piece_points split d, RationalPoint x := by
  rcases d with ⟨⟨f|i,a⟩,h⟩
  · change ∀ x ∈ insert (z f) (range (Q.quad f).v), _
    rintro x (rfl|⟨j,rfl⟩)
    · exact p.rational f (mem_univ f)
    · exact hq f j
  · change ∀ x ∈ range (p.port_vertices split i a), _
    rintro _ ⟨j,rfl⟩
    exact p.port_rational split hr i a j

theorem piece_rational (hq : Q.Rational) (hr : r.Rational) (d : p.Part split) :
    ∀ x ∈ (p.piece split d).extremePoints ℝ, RationalPoint x := by
  rw [p.piece_hull]
  exact fun x hx => p.piece_points_rat split hq hr d x (extremePoints_convexHull_subset hx)

/-- A selective split introduces one new point per split parent.
    The parity labels on its children can be inherited from that parent. -/
theorem piece_labels (E : Marking Q) :
    ∃ L : p.Part split → X → Bool,
      (∀ d, Labels (Marking.edge E) (p.piece split d) (L d)) ∧
      (∀ f j, L (p.part split (.inl f) 0) ((Q.quad f).v (j+1)) =
        !L (p.part split (.inl f) 0) ((Q.quad f).v j)) ∧
      ∀ d e, (p.piece split d ∩ p.piece split e).Nonempty →
        ∃ b, ∀ x ∈ p.piece split d ∩ p.piece split e, L e x = addBit (L d x) b := by
  obtain ⟨L,labels,alt,shared⟩ := p.region_labels E
  refine ⟨fun d => L d.val.1,?_,?_,?_⟩
  · intro d x hx y hy
    exact labels _ x (p.piece_sub split d hx) y (p.piece_sub split d hy)
  · intro f j
    simpa only [p.part_parent] using alt f j
  · intro d e hit
    have sub := inter_subset_inter (p.piece_sub split d) (p.piece_sub split e)
    obtain ⟨b,hb⟩ := shared _ _ (hit.mono sub)
    exact ⟨b,fun x hx => hb x (sub hx)⟩

#print axioms piece_labels
#print axioms piece_in
#print axioms original_facet
#print axioms piece_skin
#print axioms piece_finite
#print axioms piece_hull
#print axioms piece_points_rat
#print axioms piece_rational

end PolyHex.Prescribed.Peaks
