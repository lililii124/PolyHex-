import PeakExclusion
import PyramidPlacement
import BoundaryStart

/-!
# Coarse regions and their labels

Keep one index per quadrilateral and one per tetrahedron which is not
one of the two base cones. Counting the complement of the cone indices
gives the exact number of resulting regions.
-/

namespace PolyHex.Prescribed.Peaks
open Set Cubical Parity
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)

abbrev Leftover := {i : Fin U // p.Free i}
abbrev Index := Fin F ⊕ p.Leftover

def region : p.Index → Set X :=
  Sum.elim (fun f => peak (z f) (Q.quad f).body) (fun j => Tet (r.vertices j.val))

theorem leftover_count : Nat.card p.Leftover + 2*F = U := by
  classical
  obtain ⟨e,he⟩ := p.cone_indices
  have eq : {i | p.Free i}ᶜ = range e := by
    ext i
    constructor
    · intro no
      by_contra outside
      apply no
      intro j eq
      exact outside ⟨j,r.nodup ((he j).trans eq.symm)⟩
    · rintro ⟨j,rfl⟩ free
      exact free j (he j)
  have cnt : (range e).ncard = 2*F := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_range,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
  have sum := Set.ncard_add_ncard_compl {i | p.Free i}
  rw [eq,cnt,Nat.card_eq_fintype_card,Fintype.card_fin] at sum
  exact sum

theorem region_count : Nat.card p.Index + F = U := by
  rw [Index,Nat.card_sum,Nat.card_eq_fintype_card,Fintype.card_fin]
  have := p.leftover_count
  omega

theorem cover (x : X) : x ∈ K ↔ ∃ i, x ∈ p.region i := by
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := (r.cover x).mp hx
    by_cases free : p.Free j
    · exact ⟨.inr ⟨j,free⟩,hj⟩
    · unfold Free at free
      push_neg at free
      obtain ⟨⟨f,b⟩,eq⟩ := free
      exact ⟨.inl f,(peak_quad Q diag f (z f) x).mpr ⟨b,eq.subset hj⟩⟩
  · rintro ⟨(i|i),hi⟩
    · exact p.subset (mem_univ i) hi
    · exact (r.cover x).mpr ⟨i.val,hi⟩

theorem region_sub (i) : p.region i ⊆ K := fun x hx => (p.cover x).mpr ⟨i,hx⟩

theorem convex (i) : Convex ℝ (p.region i) := by
  cases i <;> exact convex_convexHull ℝ _

theorem compact (i) : IsCompact (p.region i) := by
  cases i with
  | inl f =>
    change IsCompact (convexHull ℝ (insert (z f) (convexHull ℝ (range (Q.quad f).v))))
    rw [PyramidFaces.insert_hull]
    exact ((finite_range _).insert _).isCompact_convexHull
  | inr j => exact (finite_range _).isCompact_convexHull

theorem interior_nonempty (i) : (interior (p.region i)).Nonempty := by
  cases i with
  | inl f => exact p.full (mem_univ f)
  | inr j =>
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((r.independent j.val).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]))

theorem region_labels (E : Marking Q) :
    ∃ L : p.Index → X → Bool,
      (∀ i, Labels (Marking.edge E) (p.region i) (L i)) ∧
      (∀ f j, L (.inl f) ((Q.quad f).v (j+1)) = !L (.inl f) ((Q.quad f).v j)) ∧
      ∀ i j, (p.region i ∩ p.region j).Nonempty →
        ∃ b, ∀ x ∈ p.region i ∩ p.region j, L j x = addBit (L i x) b := by
  have mem (i : p.Index) := (p.interior_nonempty i).mono interior_subset
  choose a ha using mem
  let L := fun i => Marking.label E (a i) false
  have labels (i) : Labels (Marking.edge E) (p.region i) (L i) :=
    (Marking.on_patch E (p.convex i) (p.region_sub i) (ha i) false).2
  exact ⟨L,labels,fun f j => Marking.alternating E (labels (.inl f)) f
    (peak_base _ _) j,fun i j => Marking.shared E (labels i) (labels j)⟩

#print axioms leftover_count
#print axioms region_count
#print axioms cover
#print axioms region_sub
#print axioms convex
#print axioms compact
#print axioms interior_nonempty
#print axioms region_labels

end PolyHex.Prescribed.Peaks
