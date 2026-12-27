import TriBudget
import ConeSimplex

/-!
# Inserting any point of a closed tetrahedron

Only the facets missing v contribute children. The support criterion
transfers the barycentric stellar subdivision to the physical tetrahedron.
It works unchanged at face, edge and vertex points.
-/
namespace PolyHex.Prescribed
open Cubical Set StellarMap

def insertTet (w : Fin 4 → X) (v : X) (a : Fin 4) : Fin 4 → X :=
  Fin.cons v (fun b : Fin 3 => w (a.succAbove b))

theorem insertTet_range (w : Fin 4 → X) (v : X) (a : Fin 4) :
    range (insertTet w v a) = insert v (w '' (univ \ {a})) := by
  change range (Fin.cons v (w ∘ a.succAbove) : Fin 4 → X) = _
  rw [Fin.range_cons,range_comp,Fin.range_succAbove,compl_eq_univ_diff]

theorem insertTet_hull (w : Fin 4 → X) (v : X) (a : Fin 4) :
    Tet (insertTet w v a) = convexHull ℝ (insert v (opposite w a)) := by
  rw [Tet,insertTet_range,opposite,PyramidFaces.insert_hull]

variable {w : Fin 4 → X} {v : X} {c : Fin 4 → ℝ}

/-- A facet contains v precisely when its opposite coordinate vanishes. -/
theorem insertTet_active (ind : AffineIndependent ℝ w) (hc : c ∈ stdSimplex ℝ (Fin 4))
    (a : Fin 4) : evaluate w c ∉ opposite w a ↔ 0 < c a := by
  rw [opposite,← eval_face]
  constructor
  · intro miss
    refine lt_of_le_of_ne (hc.1 a) (fun e => miss ⟨c,⟨hc,?_⟩,rfl⟩)
    intro k hk
    have eq : k = a := by_contra fun ne => hk ⟨mem_univ _,ne⟩
    rw [eq,e]
  · rintro pos ⟨d,hd,same⟩
    have eq := eval_injective ind hd.1 hc same
    have z := hd.2 a (fun h => h.2 rfl)
    exact pos.ne' ((congrFun eq a).symm.trans z)

/-- Place the new vertex in slot zero instead of the replaced slot. -/
theorem insertTet_child (w : Fin 4 → X) (hc : c ∈ stdSimplex ℝ (Fin 4))
    (a : Fin 4) (ha : 0 < c a) :
    Tet (insertTet w (evaluate w c) a) = child w c a := by
  rw [Tet,insertTet_range,child_hull w hc ha]
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro (rfl|⟨k,⟨_,hk⟩,rfl⟩)
    · exact ⟨a,if_pos rfl⟩
    · exact ⟨k,if_neg hk⟩
  · rintro ⟨k,rfl⟩
    by_cases h : k = a
    · exact Or.inl (if_pos h)
    · exact Or.inr ⟨k,⟨mem_univ _,h⟩,(if_neg h).symm⟩

theorem insertTet_independent (ind : AffineIndependent ℝ w) (hv : v ∈ Tet w)
    (a : Fin 4) (ha : v ∉ opposite w a) :
    AffineIndependent ℝ (insertTet w v a) := by
  have h : AffineIndependent ℝ (w ∘ a.succAbove) :=
    ind.comp_embedding (⟨a.succAbove,Fin.succAbove_right_injective⟩ : Fin 3 ↪ Fin 4)
  apply ConeSimplex.independent_cons_of_not_mem h
  intro span
  obtain ⟨y,hy,r,hr,hx⟩ := ConeSimplex.span_witness span
  rw [range_comp,Fin.range_succAbove,compl_eq_univ_diff] at hy hx
  have ex := (opposite_facet ind a).1.2.2.2
  exact ha (ex.2 hv (ex.1 hy) hx
    ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩).1

theorem insertTet_cover (ind : AffineIndependent ℝ w) (hv : v ∈ Tet w) (x : X) :
    x ∈ Tet w ↔ ∃ a, v ∉ opposite w a ∧ x ∈ Tet (insertTet w v a) := by
  rw [Tet,← eval_simplex] at hv
  obtain ⟨c,hc,rfl⟩ := hv
  rw [Tet,← cover_hull w hc,mem_iUnion₂]
  constructor
  · rintro ⟨a,ha,hit⟩
    exact ⟨a,(insertTet_active ind hc a).mpr ha,(insertTet_child w hc a ha).symm.subset hit⟩
  · rintro ⟨a,ha,hit⟩
    have pos := (insertTet_active ind hc a).mp ha
    exact ⟨a,pos,(insertTet_child w hc a pos).subset hit⟩

theorem insertTet_contact (ind : AffineIndependent ℝ w) (hv : v ∈ Tet w)
    (a b : Fin 4) (ha : v ∉ opposite w a) (hb : v ∉ opposite w b) :
    IsExtreme ℝ (Tet (insertTet w v a)) (Tet (insertTet w v a) ∩ Tet (insertTet w v b)) := by
  rw [Tet,← eval_simplex] at hv
  obtain ⟨c,hc,rfl⟩ := hv
  have pa := (insertTet_active ind hc a).mp ha
  have pb := (insertTet_active ind hc b).mp hb
  rw [insertTet_child w hc a pa,insertTet_child w hc b pb]
  exact (shared_face ind pa pb).2.1

theorem insertTet_inj (ind : AffineIndependent ℝ w) (hv : v ∈ Tet w)
    (a b : Fin 4) (ha : v ∉ opposite w a) (hb : v ∉ opposite w b)
    (eq : Tet (insertTet w v a) = Tet (insertTet w v b)) : a = b := by
  rw [Tet,← eval_simplex] at hv
  obtain ⟨c,hc,rfl⟩ := hv
  have pa := (insertTet_active ind hc a).mp ha
  have pb := (insertTet_active ind hc b).mp hb
  rw [insertTet_child w hc a pa,insertTet_child w hc b pb] at eq
  by_contra ne
  exact (shared_proper ind pa ne).2 (subset_inter Subset.rfl eq.subset)

#print axioms insertTet_range
#print axioms insertTet_hull
#print axioms insertTet_active
#print axioms insertTet_child
#print axioms insertTet_independent
#print axioms insertTet_cover
#print axioms insertTet_contact
#print axioms insertTet_inj

end PolyHex.Prescribed
