import DualConnectivity

/-!
# A rooted tree on the remaining tetrahedra

Choose a shortest walk from each tetrahedron to a fixed root. The
parent follows its first step, decreasing distance by exactly one.
Every tree edge is therefore supported by a whole triangular facet.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)

structure Rooted where
  root : p.Leftover
  parent : p.Leftover → p.Leftover
  depth : p.Leftover → ℕ
  zero : depth root = 0
  fixed : parent root = root
  descend : ∀ i, i ≠ root → p.Adjacent i (parent i) ∧ depth (parent i) + 1 = depth i

theorem spanning_tree (d : Domain K) : Nonempty p.Rooted := by
  classical
  obtain ⟨root⟩ := p.has_leftover d
  let walk : ℕ → p.Leftover → Prop :=
    Nat.rec (motive := fun _ => p.Leftover → Prop) (fun i => i = root)
      (fun _ prev i => ∃ j, p.Adjacent i j ∧ prev j)
  have self : walk 0 root := rfl
  have existsWalk (i : p.Leftover) : ∃ n, walk n i := by
    apply (p.agreement d (fun j => ∃ n, walk n j) _ root i).mp ⟨0,self⟩
    rintro a b step ⟨n,w⟩
    exact ⟨n+1,show ∃ j, p.Adjacent b j ∧ walk n j from ⟨a,p.adj_symm _ _ step,w⟩⟩
  let depth (i : p.Leftover) := Nat.find (existsWalk i)
  have shortest (i) : walk (depth i) i := Nat.find_spec (existsWalk i)
  have minimal (i n) (hi : walk n i) : depth i ≤ n := Nat.find_min' (existsWalk i) hi
  have zero : depth root = 0 := Nat.eq_zero_of_le_zero (minimal root 0 self)
  have choice (i : p.Leftover) : ∃ j, (i = root → j = root) ∧
      (i ≠ root → p.Adjacent i j ∧ depth j + 1 = depth i) := by
    by_cases h : i = root
    · exact ⟨root,fun _ => rfl,fun ne => (ne h).elim⟩
    have w := shortest i
    cases e : depth i with
    | zero =>
      rw [e] at w
      exact (h w).elim
    | succ n =>
      rw [e] at w
      change ∃ j, p.Adjacent i j ∧ walk n j at w
      obtain ⟨j,step,path⟩ := w
      have up := minimal j n path
      have down := minimal i (depth j + 1)
        (show ∃ k, p.Adjacent i k ∧ walk (depth j) k from ⟨j,step,shortest j⟩)
      exact ⟨j,fun r => (h r).elim,fun _ => ⟨step,by omega⟩⟩
  choose parent hp using choice
  exact ⟨⟨root,parent,depth,zero,(hp root).1 rfl,fun i => (hp i).2⟩⟩

#print axioms spanning_tree
end PolyHex.Prescribed.Peaks
