import BoundaryFiniteTets
import PrescribedBoundary

/-!
# The prescribed-boundary theorem on finite sets of geometric cells

The formulation below has no face or edge numbers, no incidence table,
and no input tetrahedralization in either existence assertion. Local
cyclic order is part of each quadrilateral. Only the comparison bound
uses a supplied tetrahedralization.
-/
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical

def Statement : Prop :=
  (∀ K B, Polyhedral K → Surface K B → ((∃ C, Mesh K B C) ↔ Cycles K B)) ∧
  (∀ K B, Polyhedral K → Surface K B → Cycles K B → RationalSurface B →
    ∃ C, Mesh K B C ∧ RationalMesh C) ∧
  (∃ c : ℕ, ∀ K B, Polyhedral K → Surface K B → Cycles K B →
    ∀ d T, Triangulation K B d T → ∃ C, Mesh K B C ∧ C.card ≤ c * T.card)

variable {K : Set X} {B T : Finset Tuple} {d : Tuple → Bool} {F q : ℕ}

theorem lists_exist (Q : Grid K F q) : ∃ B, Lists Q B := by
  let emb : Fin F ↪ Tuple := ⟨_,Lists.injective Q⟩
  refine ⟨Finset.univ.map emb,?_⟩
  intro v
  rw [Finset.mem_map]
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,Finset.mem_univ _,e⟩⟩

theorem statement_iff : Statement ↔ TheoremOne := by
  rw [← cycle_lattice_theorem_iff]
  constructor
  · rintro ⟨existsMesh,rat,c,bound⟩
    refine ⟨?_,?_,c,?_⟩
    · intro K F q k Q
      obtain ⟨B,h⟩ := lists_exist Q
      exact h.exists_mesh.symm.trans
        ((existsMesh K B ((domain_iff Q).mp k) h.surface).trans h.cycles)
    · intro K F q k Q parity rational
      obtain ⟨B,h⟩ := lists_exist Q
      obtain ⟨C,m,r⟩ := rat K B ((domain_iff Q).mp k) h.surface
        (h.cycles.mpr parity) (h.rational.mpr rational)
      obtain ⟨L,rl,_⟩ := h.index m
      exact ⟨_,L,rl.mpr r⟩
    · rintro K F q n k Q parity diag ⟨tri⟩
      obtain ⟨B,h⟩ := lists_exist Q
      obtain ⟨d,T,t,eq,_⟩ := h.triangulation tri
      obtain ⟨C,m,lim⟩ := bound K B ((domain_iff Q).mp k) h.surface
        (h.cycles.mpr parity) d T t
      obtain ⟨L,_⟩ := h.index m
      exact ⟨_,by rw [← eq]; exact lim,⟨L⟩⟩
  · rintro ⟨existsMesh,rat,c,bound⟩
    refine ⟨?_,?_,c,?_⟩
    · intro K B k s
      obtain ⟨q,Q,h⟩ := s.grid
      exact h.exists_mesh.trans ((existsMesh k.domain Q).trans h.cycles.symm)
    · intro K B k s parity rational
      obtain ⟨q,Q,h⟩ := s.grid
      obtain ⟨_,L,r⟩ := rat k.domain Q (h.cycles.mp parity) (h.rational.mp rational)
      obtain ⟨C,m,_,rl,_⟩ := h.erase L
      exact ⟨C,m,rl.mpr r⟩
    · intro K B k s parity d T t
      obtain ⟨q,Q,h⟩ := s.grid
      obtain ⟨_,lim,⟨L⟩⟩ := bound k.domain Q (h.cycles.mp parity) _ (h.compatible t)
      obtain ⟨C,m,eq,_⟩ := h.erase L
      exact ⟨C,m,eq.le.trans lim⟩

theorem prescribed : Statement := statement_iff.mpr prescribed_boundary

theorem exists_iff (k : Polyhedral K) (s : Surface K B) :
    (∃ C, Mesh K B C) ↔ Cycles K B :=
  prescribed.1 K B k s

theorem rational (k : Polyhedral K) (s : Surface K B) (parity : Cycles K B)
    (r : RationalSurface B) : ∃ C, Mesh K B C ∧ RationalMesh C :=
  prescribed.2.1 K B k s parity r

theorem bounded (k : Polyhedral K) (s : Surface K B) (parity : Cycles K B)
    (t : Triangulation K B d T) :
    ∃ C, Mesh K B C ∧ C.card ≤ 385568 * T.card := by
  obtain ⟨q,Q,h⟩ := s.grid
  obtain ⟨tri⟩ := h.compatible t
  obtain ⟨M,num,_⟩ := construct k.domain (Q.conditions_iff_unordered.mpr (h.cycles.mp parity)) tri
  obtain ⟨C,m,eq,_⟩ := h.erase M.lattice
  exact ⟨C,m,eq.le.trans num⟩

#print axioms Statement
#print axioms lists_exist
#print axioms statement_iff
#print axioms prescribed
#print axioms exists_iff
#print axioms rational
#print axioms bounded
end PolyHex.Prescribed.Unnumbered
