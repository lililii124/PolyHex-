import HalfFacets

/-!
# The cycle test for domains with a visibility center

On this class of solids one ordinary two-coloring of the boundary graph
suffices to express the singular obstruction. No assumption of a global
two-coloring is made for the general theorem.
-/
namespace PolyHex.Prescribed
open Set Cubical Parity
local infixl:65 " ⊕₂ " => addBit
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

def Bipartite (Q : Grid K F q) : Prop :=
  ∃ l : X → Bool, ∀ i, l (Q.edges i).1 ≠ l (Q.edges i).2

theorem coloring_extension (h : Bipartite Q) : Nonempty (Marking Q) := by
  obtain ⟨l,hl⟩ := h
  let cost : Singular.Path → Bool := fun p => l (p 0) ⊕₂ l (p 1)
  refine ⟨⟨cost,⟨?_,?_⟩,?_,?_⟩⟩
  · intro a b hab
    unfold cost
    rw [hab (left_mem_Icc.mpr zero_le_one),hab (right_mem_Icc.mpr zero_le_one)]
  · intro p
    simp only [cost,Singular.rev,sub_zero,sub_self]
    exact (by decide : ∀ a b : Bool, a ⊕₂ b = b ⊕₂ a) _ _
  · intro s
    simp only [Singular.rim,cost,Singular.side,Singular.line,sub_zero,sub_self,
      zero_smul,one_smul,zero_add,add_zero]
    exact (by decide : ∀ a b c : Bool, ((a ⊕₂ b) ⊕₂ (b ⊕₂ c)) ⊕₂ (c ⊕₂ a) = false) _ _ _
  · intro i
    simp only [cost,Singular.line,sub_zero,sub_self,zero_smul,one_smul,zero_add,add_zero]
    exact (by decide : ∀ a b : Bool, a ≠ b → a ⊕₂ b = true) _ _ (hl i)

theorem coloring_of_center (d : Domain K) {z : X} (hz : z ∈ K) (vis : Cone.Visible K z)
    (c : Marking Q) : Bipartite Q := by
  refine ⟨Marking.label c z false,?_⟩
  intro i
  obtain ⟨f,_,side⟩ := Q.side i
  let S := convexHull ℝ (insert z (Q.quad f).body)
  have incl : S ⊆ K := by
    have h : (Q.quad f).body ⊆ frontier K := fun x hx => (Q.skin x).mpr ⟨f,hx⟩
    have sub := Cone.cone_mono (z:=z) h
    rw [Cone.cone_hull z (Q.quad f).convex,
      Cone.cone_frontier d.compact.isClosed d.compact.isBounded hz vis] at sub
    exact sub
  have starts : z ∈ S := subset_convexHull ℝ _ (mem_insert _ _)
  have sub : segment ℝ (Q.edges i).1 (Q.edges i).2 ⊆ S :=
    side.1.trans ((subset_insert z _).trans (subset_convexHull ℝ _))
  have eq := (Marking.on_patch c (convex_convexHull ℝ _) incl starts false).2
    _ (sub (left_mem_segment ℝ _ _)) _ (sub (right_mem_segment ℝ _ _))
  exact (by decide : ∀ a b : Bool, a ⊕₂ b = true → a ≠ b) _ _ (eq.symm.trans (c.one i))

theorem kernel_criterion (d : Domain K) (k : HasKernel K) (Q : Grid K F q) :
    Conditions Q ↔ F % 2 = 0 ∧ Bipartite Q := by
  obtain ⟨_,_,⟨z,hz⟩,sub,vis⟩ := k
  rw [conditions_iff_marks d Q]
  exact and_congr_right fun _ =>
    ⟨fun ⟨c⟩ => coloring_of_center d (sub hz) (vis z hz) c,coloring_extension⟩

theorem convex_criterion (d : Domain K) (cv : Convex ℝ K) (Q : Grid K F q) :
    Conditions Q ↔ F % 2 = 0 ∧ Bipartite Q :=
  kernel_criterion d (convex_kernel d cv) Q

#print axioms coloring_extension
#print axioms coloring_of_center
#print axioms kernel_criterion
#print axioms convex_criterion

end PolyHex.Prescribed
