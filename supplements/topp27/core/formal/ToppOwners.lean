import BoundaryJoint

/-! Ownership of interior triangles in an arbitrary compatible triangulation. -/
namespace PolyHex.Prescribed.Compatible
open Set Cubical TriangleNeighbors

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (r : Compatible Q diag T)

private theorem point_of_cell {i k : Fin T} {x : X}
    (m : x ∈ interior (Tet (r.vertices i))) (n : x ∈ Tet (r.vertices k)) : i = k := by
  have a := FacetGeometry.extreme_interior (r.contact i k) m ⟨interior_subset m,n⟩
  have sub : Tet (r.vertices i) ⊆ Tet (r.vertices k) := a.symm.subset.trans inter_subset_right
  have b := FacetGeometry.extreme_interior (r.contact k i) (interior_mono sub m)
    ⟨n,interior_subset m⟩
  exact r.nodup (a.symm.trans ((inter_comm _ _).trans b))

theorem contact_proper {i k : Fin T} (ne : i ≠ k)
    (n : (Tet (r.vertices i) ∩ Tet (r.vertices k)).Nonempty) :
    ProperFace (Tet (r.vertices i)) (Tet (r.vertices i) ∩ Tet (r.vertices k)) := by
  refine ⟨n,?_,(convex_convexHull ℝ _).inter (convex_convexHull ℝ _),r.contact i k⟩
  intro e
  have m := CenterSplit.center_mem (r.independent i)
  exact ne (r.point_of_cell m (e.symm.subset (interior_subset m)).2)

theorem shared_face {S : Set X} {i j : Fin T} (ne : i ≠ j)
    (a : Facet (Tet (r.vertices i)) S) (b : Facet (Tet (r.vertices j)) S) :
    Tet (r.vertices i) ∩ Tet (r.vertices j) = S := by
  have sub := subset_inter a.1.2.2.2.1 b.1.2.2.2.1
  exact (a.2 _ (r.contact_proper ne (a.1.1.mono sub)) sub).symm

theorem facet_triangle {S : Set X} {i : Fin T} (a : Facet (Tet (r.vertices i)) S) :
    ∃ t : Fin 3 → X, AffineIndependent ℝ t ∧ Tri t = S := by
  obtain ⟨k,rfl,_⟩ := (tet_facet_iff (r.independent i) S).mp a
  refine ⟨r.vertices i ∘ k.succAbove,(r.independent i).comp_embedding
    (⟨k.succAbove,Fin.succAbove_right_injective⟩ : Fin 3 ↪ Fin 4),?_⟩
  rw [Tri,range_comp,Fin.range_succAbove,compl_eq_univ_diff,opposite]

theorem center_off_edges {S : Set X} {i : Fin T} (fa : Facet (Tet (r.vertices i)) S)
    (big : ¬ Collinear ℝ S) {x} (rad : Gluing.Radial Assembly.seg S x) :
    x ∉ TetSeal.edges r.vertices := by
  rintro ⟨k,b,c,h⟩
  have edge := PyramidFaces.subset_extreme (r.independent k)
    (show ({r.vertices k b,r.vertices k c} : Set X) ⊆ range (r.vertices k) by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨mem_range_self _,mem_range_self _⟩)
  have sub := FlagContact.center_forces rad
    (FlagContact.contact_down (r.contact i k) fa.1.2.2.2 edge) h
  exact big (collinear_of_span (collinear_pair ℝ _ _)
    (sub.trans (convexHull_subset_affineSpan _)))

theorem common_internal {i j : Fin T} (ne : i ≠ j)
    (big : ¬ Collinear ℝ (Tet (r.vertices i) ∩ Tet (r.vertices j))) :
    Facet (Tet (r.vertices i)) (Tet (r.vertices i) ∩ Tet (r.vertices j)) ∧
      ¬ Tet (r.vertices i) ∩ Tet (r.vertices j) ⊆ frontier K := by
  have hit : (Tet (r.vertices i) ∩ Tet (r.vertices j)).Nonempty := by
    by_contra empty
    apply big
    rw [not_nonempty_iff_eq_empty.mp empty]
    exact collinear_empty ℝ X
  have a := noncollinear_facet (r.independent i) (r.contact_proper ne hit) big
  refine ⟨a,fun outside => ?_⟩
  obtain ⟨t,_,eq⟩ := r.facet_triangle a
  have rad := Center.radial (finite_range t) (range_nonempty t)
  change Tri t = _ at eq
  unfold Tri at eq
  rw [eq] at rad
  have m := TetSeal.inside_pair r.vertices r.independent r.contact r.nodup
    (r.center_off_edges a big rad) ne.symm rad.member.1 rad.member.2
  have cover : (⋃ i, Tet (r.vertices i)) = K := by ext x; rw [mem_iUnion,r.cover]
  rw [cover] at m
  exact (outside rad.member).2 m

private theorem owner_unique {t : Fin 3 → X} (ind : AffineIndependent ℝ t)
    (i j k : Fin T) (subi : Tri t ⊆ Tet (r.vertices i))
    (subj : Tri t ⊆ Tet (r.vertices j)) (subk : Tri t ⊆ Tet (r.vertices k))
    (ij : i ≠ j) (ik : i ≠ k) : j = k := by
  obtain ⟨L,c,nz,flat,span⟩ := plane ind
  let R a := Tet (r.vertices a)
  let upper (a) := ∃ x ∈ interior (R a), c < L x
  let lower (a) := ∃ x ∈ interior (R a), -c < (-L) x
  have takes (a) : upper a ∨ lower a := by
    have full : (interior (R a)).Nonempty := ⟨_,CenterSplit.center_mem (r.independent a)⟩
    obtain ⟨x,hx,n⟩ := FacetGeometry.off_plane isOpen_interior full nz (t 0)
    have m : t 0 ∈ Tri t := subset_convexHull ℝ _ (mem_range_self 0)
    rw [map_sub,flat _ m] at n
    rcases lt_or_gt_of_ne (sub_ne_zero.mp n) with h|h
    · exact Or.inr ⟨x,hx,neg_lt_neg h⟩
    · exact Or.inl ⟨x,hx,h⟩
  have up {a b} (sa : Tri t ⊆ R a) (sb : Tri t ⊆ R b)
      (ha : upper a) (hb : upper b) : a = b := by
    obtain ⟨_,hx,hit⟩ := shared_interior sa sb (convex_convexHull ℝ _) (convex_convexHull ℝ _)
      (r.contact a b) flat span ha hb
    exact r.point_of_cell hx hit
  have negFlat (x) (hx : x ∈ Tri t) : (-L) x = -c := congrArg Neg.neg (flat x hx)
  have negSpan (x) (hx : (-L) x = -c) : x ∈ affineSpan ℝ (range t) :=
    span x (neg_injective hx)
  have down {a b} (sa : Tri t ⊆ R a) (sb : Tri t ⊆ R b)
      (ha : lower a) (hb : lower b) : a = b := by
    obtain ⟨_,hx,hit⟩ := shared_interior sa sb (convex_convexHull ℝ _) (convex_convexHull ℝ _)
      (r.contact a b) negFlat negSpan ha hb
    exact r.point_of_cell hx hit
  rcases takes i with h|h
  · exact down subj subk
      ((takes j).resolve_left (fun u => ij (up subi subj h u)))
      ((takes k).resolve_left (fun u => ik (up subi subk h u)))
  · exact up subj subk
      ((takes j).resolve_right (fun u => ij (down subi subj h u)))
      ((takes k).resolve_right (fun u => ik (down subi subk h u)))

theorem two_owners {S : Set X} (has : ∃ i, Facet (Tet (r.vertices i)) S)
    (internal : ¬ S ⊆ frontier K) :
    ∃ i j, i ≠ j ∧ Tet (r.vertices i) ∩ Tet (r.vertices j) = S ∧
      ∀ k, Facet (Tet (r.vertices k)) S ↔ (k = i ∨ k = j) := by
  obtain ⟨i,a⟩ := has
  obtain ⟨t,ind,rfl⟩ := r.facet_triangle a
  obtain ⟨x,hx,out⟩ := not_subset.mp internal
  have sub := a.1.2.2.2.1
  have inside : x ∈ interior K := by_contra fun n =>
    out ⟨subset_closure ((r.cover _).mpr ⟨i,sub hx⟩),n⟩
  have rad := Center.radial (finite_range t) (range_nonempty t)
  obtain ⟨y,hy,o⟩ := FacetGeometry.near_point isOpen_interior inside (Center.mean (range t))
  have yt := a.1.2.2.1.openSegment_subset hx rad.member o
  obtain ⟨j,ne,yj⟩ := TriangleNeighbors.second (fun k => Tet (r.vertices k)) r.cover
    (fun k => (finite_range _).isClosed_convexHull) i a.1 yt hy
  have hit := ((r.contact i j).2 (sub hx) (sub rad.member) ⟨sub yt,yj⟩ o).2.2
  have sj : Tri t ⊆ Tet (r.vertices j) :=
    FlagContact.center_forces rad (FlagContact.contact_down (r.contact i j) a.1.2.2.2 IsExtreme.rfl) hit
  have eq := (a.2 _ (r.contact_proper ne.symm ⟨y,sub yt,yj⟩) (subset_inter sub sj)).symm
  have ex := r.contact j i
  rw [inter_comm,eq] at ex
  have b := TriangleNeighbors.facet (r.independent j) ind ex
  refine ⟨i,j,ne.symm,eq,fun k => ⟨?_,?_⟩⟩
  · intro fk
    by_cases e : k = i
    · exact Or.inl e
    exact Or.inr (r.owner_unique ind i k j sub fk.1.2.2.2.1 sj (Ne.symm e) ne.symm)
  · rintro (rfl|rfl)
    · exact a
    · exact b

theorem face_noncollinear {S : Set X} {i : Fin T}
    (a : Facet (Tet (r.vertices i)) S) : ¬ Collinear ℝ S := by
  obtain ⟨t,ind,rfl⟩ := r.facet_triangle a
  intro bad
  have d := (bad.subset (subset_convexHull ℝ (range t))).finrank_le_one
  rw [ind.finrank_vectorSpan (n:=2) (by decide)] at d
  exact (by decide : ¬2 ≤ (1:ℕ)) d

theorem unique_exterior {S : Set X} {i j : Fin T} (out : S ⊆ frontier K)
    (a : Facet (Tet (r.vertices i)) S) (b : Facet (Tet (r.vertices j)) S) :
    i = j := by
  by_contra ne
  have eq := r.shared_face ne a b
  exact (r.common_internal ne (eq.symm ▸ r.face_noncollinear a)).2 (eq.subset.trans out)

#print axioms unique_exterior
#print axioms shared_face
#print axioms common_internal
#print axioms two_owners
end PolyHex.Prescribed.Compatible
