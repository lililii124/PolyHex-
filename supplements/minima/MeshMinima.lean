import PullMesh

/-!
# Minimum numbers of tetrahedra and hexahedra

The boundary quadrangulation is fixed in all three minimizations.
The comparison tetrahedralizations may choose their diagonals and
may have arbitrary real interior vertices. IsLeast gives both an
attaining mesh and a lower bound for every competitor.
-/
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical

def tetCounts (K : Set X) (B : Finset Tuple) : Set ℕ :=
  {n | ∃ d T, Triangulation K B d T ∧ T.card = n}

def hexCounts (K : Set X) (B : Finset Tuple) : Set ℕ :=
  {n | ∃ C, Mesh K B C ∧ C.card = n}

def rationalHexCounts (K : Set X) (B : Finset Tuple) : Set ℕ :=
  {n | ∃ C, Mesh K B C ∧ RationalMesh C ∧ C.card = n}

variable {K : Set X} {B : Finset Tuple} {t r q : ℕ}

private theorem nat_min {N : Set ℕ} (h : N.Nonempty) : ∃ n, IsLeast N n := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hn => Nat.find_min' h hn⟩

/-- The diagonal assignment can be chosen before the hexahedral mesh. -/
theorem six_lower (k : Domain K) (s : Surface K B)
    (ht : IsLeast (tetCounts K B) t) (hr : r ∈ hexCounts K B) :
    t ≤ 6 * r := by
  obtain ⟨d,h⟩ := pulling_diagonals k s
  obtain ⟨C,m,rfl⟩ := hr
  obtain ⟨T,tri,le⟩ := h C m
  exact (ht.2 (show T.card ∈ tetCounts K B from ⟨d,T,tri,rfl⟩)).trans le

theorem compare_minima (k : Domain K) (s : Surface K B)
    (p : Cycles K B) (a : RationalSurface B)
    (ht : IsLeast (tetCounts K B) t) (hr : IsLeast (hexCounts K B) r)
    (hq : IsLeast (rationalHexCounts K B) q) :
    t ≤ 6 * r ∧ r ≤ q ∧ q ≤ 385568 * t := by
  refine ⟨six_lower k s ht hr.1,?_,?_⟩
  · obtain ⟨C,m,_,eq⟩ := hq.1
    exact hr.2 ⟨C,m,eq⟩
  · obtain ⟨_,Q,_⟩ := s.grid
    obtain ⟨_,T,tri,eq⟩ := ht.1
    obtain ⟨C,m,num,rat⟩ := bounded_joint ((domain_iff Q).mp k) s p tri
    rw [eq] at num
    exact (hq.2 (show C.card ∈ rationalHexCounts K B from ⟨C,m,rat a,rfl⟩)).trans num

/-- The proof constructs all three minima from the domain, surface,
cycle conditions and rationality of the prescribed vertices alone. -/
theorem minimum_sizes (k : Domain K) (s : Surface K B)
    (p : Cycles K B) (a : RationalSurface B) :
    ∃ t r q : ℕ, IsLeast (tetCounts K B) t ∧ IsLeast (hexCounts K B) r ∧
      IsLeast (rationalHexCounts K B) q ∧
      t ≤ 6 * r ∧ r ≤ q ∧ q ≤ 385568 * t := by
  obtain ⟨_,Q,_⟩ := s.grid
  have poly := (domain_iff Q).mp k
  obtain ⟨d,T,tri,_⟩ := minimum_comparison poly s
  obtain ⟨C,m,rat⟩ := rational poly s p a
  obtain ⟨t,ht⟩ := nat_min (N := tetCounts K B) ⟨_,d,T,tri,rfl⟩
  obtain ⟨r,hr⟩ := nat_min (N := hexCounts K B) ⟨_,C,m,rfl⟩
  obtain ⟨q,hq⟩ := nat_min (N := rationalHexCounts K B) ⟨_,C,m,rat,rfl⟩
  exact ⟨t,r,q,ht,hr,hq,compare_minima k s p a ht hr hq⟩

/-- Interpret the quotient as real division, so no integer rounding
can weaken the lower bound. The final comparison follows by composition. -/
theorem minimum_sandwich (k : Domain K) (s : Surface K B)
    (p : Cycles K B) (a : RationalSurface B) :
    ∃ t r q : ℕ, IsLeast (tetCounts K B) t ∧ IsLeast (hexCounts K B) r ∧
      IsLeast (rationalHexCounts K B) q ∧
      (t : ℝ) / 6 ≤ (r : ℝ) ∧ r ≤ q ∧ q ≤ 385568 * t ∧ q ≤ 2313408 * r := by
  obtain ⟨t,r,q,ht,hr,hq,low,mid,high⟩ := minimum_sizes k s p a
  refine ⟨t,r,q,ht,hr,hq,?_,mid,high,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6),mul_comm (r : ℝ)]
    exact_mod_cast low
  · calc
      q ≤ 385568 * t := high
      _ ≤ 385568 * (6 * r) := Nat.mul_le_mul_left _ low
      _ = 2313408 * r := by rw [← Nat.mul_assoc]

#print axioms six_lower
#print axioms compare_minima
#print axioms minimum_sizes
#print axioms minimum_sandwich
end PolyHex.Prescribed.Unnumbered
