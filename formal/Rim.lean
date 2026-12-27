import StarLink

/-! The old vertices around a point and the ones on a prescribed seam. -/

namespace PolyHex.Prescribed.Refined
open Set Cubical

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag T)

def rim (v : X) : Set X :=
  {x | x ∈ t.star v ∧ (∃ i a, t.vertices i a = x) ∧ x ≠ v}

def seamPoints (v : X) (j k : Fin F × Bool) : Set X :=
  t.rim v ∩ (Q.triangle diag j ∩ Q.triangle diag k)

theorem rim_finite (v : X) : (t.rim v).Finite := by
  refine (finite_range (fun p : Fin T × Fin 4 => t.vertices p.1 p.2)).subset ?_
  rintro x ⟨_,⟨i,a,h⟩,_⟩
  exact ⟨(i,a),h⟩

theorem seam_finite (v : X) (j k : Fin F × Bool) : (t.seamPoints v j k).Finite :=
  (t.rim_finite v).subset inter_subset_left

#print axioms rim_finite
#print axioms seam_finite

end PolyHex.Prescribed.Refined
