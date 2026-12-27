import PassageBatch

/-!
# Closure of the remaining open region of a parent

A finite union of full closed convex cells is regular closed. Removing
the union from the parent's interior and taking the closure creates
no new interior points. The result covers the parent together with
the removed cells, and meets each of them only on both boundaries.
These identities do not require a manifold hypothesis on the remainder.
-/
namespace PolyHex.Prescribed
open Set Cubical

namespace Residue
variable {P H : Set X}

def rest (P H : Set X) : Set X := closure (interior P \ H)

theorem regular_convex (cl : IsClosed P) (cv : Convex ℝ P) (full : (interior P).Nonempty) :
    closure (interior P) = P := by
  refine Subset.antisymm (closure_minimal interior_subset cl) ?_
  obtain ⟨y,hy⟩ := full
  intro x hx
  exact closure_mono (cv.openSegment_interior_self_subset_interior hy hx)
    (segment_subset_closure_openSegment (right_mem_segment ℝ y x))

theorem regular_union {I : Type} [Finite I] (C : I → Set X)
    (cl : ∀ i, IsClosed (C i)) (cv : ∀ i, Convex ℝ (C i))
    (full : ∀ i, (interior (C i)).Nonempty) :
    closure (interior (⋃ i, C i)) = ⋃ i, C i := by
  refine Subset.antisymm
    (closure_minimal interior_subset (isClosed_iUnion_of_finite cl)) (iUnion_subset ?_)
  intro i
  exact (regular_convex (cl i) (cv i) (full i)).symm.subset.trans
    (closure_mono (interior_mono (subset_iUnion C i)))

theorem sub (cp : IsClosed P) : rest P H ⊆ P :=
  closure_minimal (diff_subset.trans interior_subset) cp

theorem compact (hp : IsCompact P) : IsCompact (rest P H) :=
  hp.of_isClosed_subset isClosed_closure (sub hp.isClosed)

theorem misses (P H : Set X) : Disjoint (rest P H) (interior H) := by
  have inc := closure_mono (show interior P \ H ⊆ Hᶜ from fun _ h => h.2)
  rw [closure_compl] at inc
  exact disjoint_left.mpr (fun _ h => inc h)

theorem interior_eq (cp : IsClosed P) (rh : closure (interior H) = H) :
    interior (rest P H) = interior P \ H := by
  have ch : IsClosed H := rh ▸ isClosed_closure
  have up := interior_mono (show rest P H ⊆ (interior H)ᶜ from
    fun _ h => disjoint_left.mp (misses P H) h)
  rw [interior_compl,rh] at up
  exact Subset.antisymm (fun _ hx => ⟨interior_mono (sub cp) hx,up hx⟩)
    (interior_maximal subset_closure (isOpen_interior.sdiff ch))

theorem regular (cp : IsClosed P) (rh : closure (interior H) = H) :
    closure (interior (rest P H)) = rest P H := by
  rw [interior_eq cp rh,rest]

theorem cover (rp : closure (interior P) = P) (ch : IsClosed H) (inc : H ⊆ P) :
    P = rest P H ∪ H := by
  have cp : IsClosed P := rp ▸ isClosed_closure
  refine Subset.antisymm (rp.symm.subset.trans ?_) (union_subset (sub cp) inc)
  apply closure_minimal _ (IsClosed.union isClosed_closure ch)
  intro x hx
  by_cases h : x ∈ H
  · exact Or.inr h
  exact Or.inl (subset_closure ⟨hx,h⟩)

theorem inter_support (cp : IsClosed P) (rh : closure (interior H) = H) :
    rest P H ∩ H = frontier (rest P H) ∩ H := by
  have cl : IsClosed (rest P H) := isClosed_closure
  refine Subset.antisymm ?_ (inter_subset_inter cl.frontier_subset (Subset.refl _))
  rintro x ⟨hr,hh⟩
  exact ⟨⟨subset_closure hr,fun h => ((interior_eq cp rh).subset h).2 hh⟩,hh⟩

theorem inter_frontier (P H : Set X) : rest P H ∩ H ⊆ frontier H :=
  fun _ h => ⟨subset_closure h.2,disjoint_left.mp (misses P H) h.1⟩

theorem common_boundary (cp : IsClosed P) (rh : closure (interior H) = H) :
    rest P H ∩ H = frontier (rest P H) ∩ frontier H := by
  have cl : IsClosed (rest P H) := isClosed_closure
  have ch : IsClosed H := rh ▸ isClosed_closure
  exact Subset.antisymm (subset_inter ((inter_support cp rh).subset.trans inter_subset_left)
    (inter_frontier P H)) (inter_subset_inter cl.frontier_subset ch.frontier_subset)

theorem frontier_eq (cp : IsClosed P) (rh : closure (interior H) = H) :
    frontier (rest P H) = (rest P H ∩ frontier P) ∪ (rest P H ∩ H) := by
  have cl : IsClosed (rest P H) := isClosed_closure
  apply Subset.antisymm
  · intro x hx
    have hr := cl.frontier_subset hx
    by_cases h : x ∈ H
    · exact Or.inr ⟨hr,h⟩
    exact Or.inl ⟨hr,subset_closure (sub cp hr),
      fun hi => hx.2 ((interior_eq cp rh).symm.subset ⟨hi,h⟩)⟩
  · refine union_subset ?_ ((inter_support cp rh).subset.trans inter_subset_left)
    exact fun _ hx => ⟨subset_closure hx.1,fun h => hx.2.2 (interior_mono (sub cp) h)⟩

theorem frontier_sub (cp : IsClosed P) (rh : closure (interior H) = H) :
    frontier (rest P H) ⊆ frontier P ∪ frontier H := by
  rw [frontier_eq cp rh]
  exact union_subset_union inter_subset_right (inter_frontier P H)

/-- Away from the parent boundary the two frontiers coincide. -/
theorem inner_frontier (cp : IsClosed P) (rh : closure (interior H) = H) :
    interior P ∩ frontier (rest P H) = interior P ∩ frontier H := by
  have ch : IsClosed H := rh ▸ isClosed_closure
  apply Subset.antisymm
  · rintro x ⟨hi,hf⟩
    exact ⟨hi,(frontier_sub cp rh hf).resolve_left (fun h => h.2 hi)⟩
  · rintro x ⟨hi,hf⟩
    have ext : x ∈ closure Hᶜ := by rw [closure_compl]; exact hf.2
    have hr : x ∈ rest P H := isOpen_interior.inter_closure ⟨hi,ext⟩
    exact ⟨hi,((inter_support cp rh).subset ⟨hr,ch.frontier_subset hf⟩).1⟩

#print axioms rest
#print axioms regular_convex
#print axioms regular_union
#print axioms sub
#print axioms compact
#print axioms misses
#print axioms interior_eq
#print axioms regular
#print axioms cover
#print axioms inter_support
#print axioms inter_frontier
#print axioms common_boundary
#print axioms frontier_eq
#print axioms frontier_sub
#print axioms inner_frontier

end Residue

namespace Peaks.Retained.RouteMarks.Openings.Batch
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {u : p.Part R.split} (B : O.Batch u)

def support : Set X := ⋃ i, (B.hex i).cell.body

def rest : Set X := closure (interior (p.piece R.split u) \ B.support)

theorem support_iff (x : X) : x ∈ B.support ↔ ∃ i, x ∈ (B.hex i).cell.body := mem_iUnion

theorem cell_sub (i) : (B.hex i).cell.body ⊆ B.support :=
  subset_iUnion (fun j => (B.hex j).cell.body) i

theorem support_sub : B.support ⊆ p.piece R.split u := iUnion_subset B.inside

theorem support_compact : IsCompact B.support :=
  isCompact_iUnion (fun i => Projection.cell_compact (B.hex i).cell)

theorem support_closed : IsClosed B.support := B.support_compact.isClosed

theorem support_regular : closure (interior B.support) = B.support :=
  Residue.regular_union (fun i => (B.hex i).cell.body) (fun i => (B.hex i).cell.closed)
    (fun i => (B.hex i).cell.convex) (fun i => (B.hex i).full)

theorem rest_closed : IsClosed B.rest := isClosed_closure

theorem rest_sub : B.rest ⊆ p.piece R.split u :=
  Residue.sub (p.piece_compact R.split u).isClosed

theorem rest_compact : IsCompact B.rest := Residue.compact (p.piece_compact R.split u)

theorem rest_interior : interior B.rest = interior (p.piece R.split u) \ B.support :=
  Residue.interior_eq (p.piece_compact R.split u).isClosed B.support_regular

theorem rest_regular : closure (interior B.rest) = B.rest :=
  Residue.regular (p.piece_compact R.split u).isClosed B.support_regular

theorem rest_cover : p.piece R.split u = B.rest ∪ B.support :=
  Residue.cover (Residue.regular_convex (p.piece_compact R.split u).isClosed
    (p.piece_convex R.split u) (p.piece_interior R.split u)) B.support_closed B.support_sub

theorem rest_misses : Disjoint B.rest (interior B.support) :=
  Residue.misses (p.piece R.split u) B.support

theorem rest_inter_support : B.rest ∩ B.support = frontier B.rest ∩ B.support :=
  Residue.inter_support (p.piece_compact R.split u).isClosed B.support_regular

theorem rest_common_boundary : B.rest ∩ B.support = frontier B.rest ∩ frontier B.support :=
  Residue.common_boundary (p.piece_compact R.split u).isClosed B.support_regular

theorem rest_frontier : frontier B.rest ⊆ frontier (p.piece R.split u) ∪ frontier B.support :=
  Residue.frontier_sub (p.piece_compact R.split u).isClosed B.support_regular

theorem rest_frontier_eq : frontier B.rest =
    (B.rest ∩ frontier (p.piece R.split u)) ∪ (B.rest ∩ B.support) :=
  Residue.frontier_eq (p.piece_compact R.split u).isClosed B.support_regular

theorem rest_inner_frontier : interior (p.piece R.split u) ∩ frontier B.rest =
    interior (p.piece R.split u) ∩ frontier B.support :=
  Residue.inner_frontier (p.piece_compact R.split u).isClosed B.support_regular

theorem rest_inter_cell (i) :
    B.rest ∩ (B.hex i).cell.body = frontier B.rest ∩ frontier (B.hex i).cell.body := by
  refine Subset.antisymm ?_ (inter_subset_inter B.rest_closed.frontier_subset
    (B.hex i).cell.closed.frontier_subset)
  rintro x ⟨hr,hi⟩
  exact ⟨(B.rest_inter_support.subset ⟨hr,B.cell_sub i hi⟩).1,
    subset_closure hi,fun h => disjoint_left.mp B.rest_misses hr (interior_mono (B.cell_sub i) h)⟩

theorem rest_frontier_cells : frontier B.rest =
    (B.rest ∩ frontier (p.piece R.split u)) ∪
    ⋃ i, frontier B.rest ∩ frontier (B.hex i).cell.body := by
  conv_lhs => rw [B.rest_frontier_eq]
  simp_rw [← B.rest_inter_cell]
  rw [support,inter_iUnion]

#print axioms support
#print axioms rest
#print axioms support_iff
#print axioms cell_sub
#print axioms support_sub
#print axioms support_compact
#print axioms support_closed
#print axioms support_regular
#print axioms rest_closed
#print axioms rest_sub
#print axioms rest_compact
#print axioms rest_interior
#print axioms rest_regular
#print axioms rest_cover
#print axioms rest_misses
#print axioms rest_inter_support
#print axioms rest_common_boundary
#print axioms rest_frontier
#print axioms rest_frontier_eq
#print axioms rest_inner_frontier
#print axioms rest_inter_cell
#print axioms rest_frontier_cells

end Peaks.Retained.RouteMarks.Openings.Batch
end PolyHex.Prescribed
