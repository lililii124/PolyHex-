import BoundaryUnnumbered
import BoundaryFiniteSkin
import BoundaryCycleClass
import SimultaneousBoundary

/-!
# A single geometric mesh for the rational and size conclusions

Choose a compatible comparison triangulation of minimum cardinality
over all boundary diagonal assignments. Rationalizing its interior
vertices need not increase this cardinality. The resulting mesh
satisfies the size bound for every comparison triangulation at once.
-/
namespace PolyHex.Prescribed.Unnumbered
open Cubical
variable {K : Set X} {B : Finset Tuple} {d : Tuple → Bool} {T : Finset Tuple}

theorem minimum_comparison (k : Polyhedral K) (s : Surface K B) :
    ∃ d T, Triangulation K B d T ∧
      ∀ d' T', Triangulation K B d' T' → T.card ≤ T'.card := by
  classical
  obtain ⟨q,Q,h⟩ := s.grid
  let P := fun n : ℕ => ∃ d T, Triangulation K B d T ∧ T.card = n
  have ex : ∃ n, P n := by
    obtain ⟨n,t,_⟩ := fixed_boundary k.domain Q (fun _ => false)
    obtain ⟨d,T,tri,eq,_⟩ := h.triangulation t
    exact ⟨n,d,T,tri,eq⟩
  obtain ⟨d,T,tri,eq⟩ := Nat.find_spec ex
  refine ⟨d,T,tri,fun d' T' t' => ?_⟩
  rw [eq]
  exact Nat.find_min' ex (show P T'.card from ⟨d',T',t',rfl⟩)

theorem bounded_joint (k : Polyhedral K) (s : Surface K B) (p : Cycles K B)
    (t : Triangulation K B d T) :
    ∃ C, Mesh K B C ∧ C.card ≤ 385568 * T.card ∧
      (RationalSurface B → RationalMesh C) := by
  obtain ⟨q,Q,h⟩ := s.grid
  obtain ⟨tri⟩ := h.compatible t
  obtain ⟨M,num,rat⟩ := construct_joint k.domain
    (Q.conditions_iff_unordered.mpr (h.cycles.mp p)) tri
  obtain ⟨C,m,eq,r,_⟩ := h.erase M.lattice
  exact ⟨C,m,eq.le.trans num,fun qrat =>
    r.mpr (M.lattice_rational.mpr (rat (h.rational.mp qrat)))⟩

theorem simultaneous (k : Polyhedral K) (s : Surface K B) :
    (∃ C, Mesh K B C ∧ (RationalSurface B → RationalMesh C) ∧
      ∀ d T, Triangulation K B d T → C.card ≤ 385568 * T.card) ↔ Cycles K B := by
  constructor
  · rintro ⟨C,m,_⟩
    exact (exists_iff k s).mp ⟨C,m⟩
  · intro p
    obtain ⟨d,T,t,least⟩ := minimum_comparison k s
    obtain ⟨C,m,bound,rat⟩ := bounded_joint k s p t
    exact ⟨C,m,rat,fun d' T' t' => bound.trans (Nat.mul_le_mul_left _ (least d' T' t'))⟩

#print axioms minimum_comparison
#print axioms bounded_joint
#print axioms simultaneous
end PolyHex.Prescribed.Unnumbered
