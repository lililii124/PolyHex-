import FaceRule

/-!
# Comparing boundary traces without a global vertex coloring

The predicate Z names the equal-label edges in physical coordinates.
Restrictions of Z to tetrahedra suffice. Adjacent local labelings are
allowed to differ by simultaneous reversal.
-/
namespace PolyHex.TileRule
open Set Cubical Prescribed StellarMap
open LocalSplit (Common)
noncomputable section

abbrev Relation := X → X → Prop

def Labels (Z : Relation) (v : LocalSplit.Tet) (c : Fin 4 → Bool) : Prop :=
  ∀ i j, Z (v i) (v j) ↔ c i = c j

variable {K B : Set X} {I J : Type} {L : HexFilling K I} {N : HexFilling B J}
  {v u : LocalSplit.Tet} {Z : Relation} {w : Weight} {s x y : X}

def Ready (w : Weight) (Z : Relation) (L : HexFilling K I) (v : LocalSplit.Tet) : Prop :=
  ∃ c, Labels Z v c ∧ Fits w L v c

theorem Ready.symm (h : Ready w Z L v) (hx : x ∈ range v) (hy : y ∈ range v) :
    Z x y ↔ Z y x := by
  obtain ⟨c,lab,_⟩ := h
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  rw [lab,lab,eq_comm]

theorem Ready.trans (h : Ready w Z L v) (hs : s ∈ range v) (hx : x ∈ range v)
    (hy : y ∈ range v) (a : Z s x) (b : Z x y) : Z s y := by
  obtain ⟨c,lab,_⟩ := h
  obtain ⟨k,rfl⟩ := hs
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact (lab k j).mpr (((lab k i).mp a).trans ((lab i j).mp b))

theorem Ready.two (h : Ready w Z L v) (hs : s ∈ range v) (hx : x ∈ range v)
    (hy : y ∈ range v) (a : ¬ Z s x) (b : ¬ Z s y) : Z x y := by
  obtain ⟨c,lab,_⟩ := h
  obtain ⟨k,rfl⟩ := hs
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact (lab i j).mpr ((by decide : ∀ p q r : Bool, p ≠ q → p ≠ r → q = r)
    (c k) (c i) (c j) (mt (lab k i).mpr a) (mt (lab k j).mpr b))

theorem Ready.traces (h : Ready w Z L v) (hs : s ∈ range v) (hx : x ∈ range v)
    (hy : y ∈ range v) (sx : s ≠ x) (sy : s ≠ y) (xy : x ≠ y) (edge : Z x y) :
    (¬ Z s x → Mixed w L s x y) ∧ (Z s x → Mixed w L (center s x y) x y) := by
  obtain ⟨c,lab,fit⟩ := h
  obtain ⟨k,rfl⟩ := hs
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have f := fit k i j (fun e => sx (congrArg v e)) (fun e => sy (congrArg v e))
    (fun e => xy (congrArg v e)) ((lab i j).mp edge)
  exact ⟨fun a => f.1 (mt (lab k i).mpr a),fun a => f.2 ((lab k i).mp a)⟩

theorem tri_cycle (s x y) : Tri ![s,x,y] = Tri ![x,y,s] := by
  rw [LocalSplit.branch_tri,LocalSplit.branch_tri]
  apply congrArg (convexHull ℝ)
  ext z
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem tri_swap (s x y) : Tri ![s,x,y] = Tri ![s,y,x] := by
  rw [LocalSplit.branch_tri,LocalSplit.branch_tri,pair_comm x y]

theorem fan_cover (s x y : X) {p : X} (hp : p ∈ Tri ![s,x,y]) :
    p ∈ Tri ![center s x y,x,y] ∨ p ∈ Tri ![center x y s,y,s] ∨
      p ∈ Tri ![center y s x,s,x] := by
  let t : Fin 3 → X := ![s,x,y]
  let a : Fin 3 → ℝ := fun _ => 1/3
  have ha : a ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun _ => by norm_num [a],?_⟩
    norm_num [Fin.sum_univ_three,a]
  have ev : evaluate t a = center s x y := by
    rw [evaluate_apply,Fin.sum_univ_three,center,smul_add,smul_add]
    rfl
  obtain ⟨k,hk⟩ := mem_iUnion.mp ((cover_hull t ha).symm.subset hp)
  obtain ⟨pos,hk⟩ := mem_iUnion.mp hk
  rw [child_hull t ha pos] at hk
  have rows : replaced t a k = ![![center s x y,x,y],![s,center s x y,y],![s,x,center s x y]] k := by
    funext i
    fin_cases k <;> fin_cases i <;> simp [replaced,ev,t]
    rfl
  rw [rows] at hk
  fin_cases k
  · exact Or.inl hk
  · right; left
    rw [← center_rotate s x y,← tri_cycle s (center s x y) y]
    exact hk
  · right; right
    rw [center_rotate y s x,tri_cycle]
    exact hk

#print axioms Labels
#print axioms Ready
#print axioms Ready.symm
#print axioms Ready.trans
#print axioms Ready.two
#print axioms Ready.traces
#print axioms tri_cycle
#print axioms tri_swap
#print axioms fan_cover
end
end PolyHex.TileRule
