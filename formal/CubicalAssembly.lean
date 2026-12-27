import Assembly
import Cubical

/-!
# Applying geometric assembly to indexed cubical meshes

Local certificates for a prescribed original edge only need a nontrivial
segment that is an extreme subset of a single local body. Its endpoints
are recovered as corners, and contacts with any other cell are controlled
by the assembled face-to-face property.
-/

namespace PolyHex.Cubical

open PolyHex.Assembly

variable {I : Type} {J : I → Type} {P : I → Set X} {K : Set X}

def localBodies (m : ∀ i, Mesh (P i) (J i)) (i : I) (a : J i) : Set X :=
  ((m i).cell a).body

theorem cubical_layout (m : ∀ i, Mesh (P i) (J i)) : Layout P (localBodies m) where
  convex := fun i a => ((m i).cell a).convex
  closed := fun i a => ((m i).cell a).closed
  cover := fun i => (m i).cover
  meet := fun i => (m i).meet

/-- Assemble the actual local cells without changing their corner data. -/
def assemble_cubical (m : ∀ i, Mesh (P i) (J i))
    (shared : Interfaces P (localBodies m)) (dest : ∀ x, x ∈ K ↔ ∃ i, x ∈ P i) :
    Mesh K (Σ i, J i) where
  cell := fun a => (m a.1).cell a.2
  cover := (assemble (cubical_layout m) shared dest).cover
  meet := (assemble (cubical_layout m) shared dest).meet

/-- An endpoint of a real segment is extreme in that segment. -/
theorem segment_endpoint (x y : X) : x ∈ (segment ℝ x y).extremePoints ℝ := by
  refine ⟨left_mem_segment ℝ x y, ?_⟩
  intro p hp q hq hs
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := hp
  obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hq
  obtain ⟨a,b,ha,hb,hab,eq⟩ := hs
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
      smul_add, smul_add, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, ← add_smul, hab, one_smul] at eq
  have zero : (a*s+b*t) • (y-x) = 0 := add_right_cancel (eq.trans (zero_add x).symm)
  rcases smul_eq_zero.mp zero with h | h
  · obtain ⟨as0, bt0⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg ha.le hs0) (mul_nonneg hb.le ht0)).mp h
    rw [(mul_eq_zero.mp as0).resolve_left ha.ne', (mul_eq_zero.mp bt0).resolve_left hb.ne',
      AffineMap.lineMap_apply_zero]
    exact ⟨rfl, rfl⟩
  · rw [sub_eq_zero.mp h, AffineMap.lineMap_same_apply, AffineMap.lineMap_same_apply]
    exact ⟨rfl, rfl⟩

/-- A geometric edge occurrence with the indicated endpoint order. -/
def Occurs (c : HexCell) (x y : X) : Prop :=
  ∃ u v, Adj u v ∧ c.corner u = x ∧ c.corner v = y

theorem edge_iff (c : HexCell) (x y : X) :
    Occurs c x y ↔ x ≠ y ∧ IsExtreme ℝ c.body (segment ℝ x y) := by
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩
    obtain ⟨ne, ex⟩ := (c.edges u v).mp h
    exact ⟨fun eq => ne (c.injective eq), ex⟩
  · rintro ⟨ne, ex⟩
    have hx := ex.extremePoints_subset_extremePoints (segment_endpoint x y)
    have hy := segment_endpoint y x
    rw [segment_symm] at hy
    have hy' := ex.extremePoints_subset_extremePoints hy
    rw [c.vertices] at hx hy'
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy'
    refine ⟨u,v, (c.edges u v).mpr ⟨?_, ?_⟩, hu, hv⟩
    · intro h
      exact ne (hu.symm.trans ((congrArg c.corner h).trans hv))
    · rw [hu,hv]
      exact ex

variable {ι : Type} {x y z : X}

/-- Every cell touching the open edge has that entire edge and both
    endpoints. The ordered witnesses can be different local corner labels. -/
theorem Mesh.edge_transfer (m : Mesh K ι) {i j : ι}
    (h : Occurs (m.cell i) x y) (hz : z ∈ openSegment ℝ x y)
    (hit : z ∈ (m.cell j).body) : Occurs (m.cell j) x y := by
  obtain ⟨ne, ex⟩ := (edge_iff _ _ _).mp h
  obtain ⟨hx, hy⟩ := (m.meet i j).2 (ex.1 (left_mem_segment ℝ x y))
    (ex.1 (right_mem_segment ℝ x y)) ⟨ex.1 (openSegment_subset_segment ℝ x y hz), hit⟩ hz
  exact (edge_iff _ _ _).mpr ⟨ne, m.transfer ex ((m.cell j).convex.segment_subset hx.2 hy.2)⟩

theorem Mesh.no_edge_split (m : Mesh K ι) {i : ι}
    (h : Occurs (m.cell i) x y) (hz : z ∈ openSegment ℝ x y) (j : ι) :
    z ∉ Set.range (m.cell j).corner := by
  rintro ⟨u, rfl⟩
  have atJ := m.edge_transfer h hz ((m.cell j).inside u)
  obtain ⟨ne, ex⟩ := (edge_iff _ _ _).mp atJ
  obtain ⟨a,b⟩ := ((m.cell j).extreme u).2
    (ex.1 (left_mem_segment ℝ x y)) (ex.1 (right_mem_segment ℝ x y)) hz
  exact ne (a.trans b.symm)

#print axioms assemble_cubical
#print axioms segment_endpoint
#print axioms edge_iff
#print axioms Mesh.edge_transfer
#print axioms Mesh.no_edge_split

variable {ε : Type}

/-- Original segments are supplied independently of the cell indices.
    Only one local geometric edge certificate is needed per segment. -/
def LocalEdges (m : ∀ i, Mesh (P i) (J i)) (ends : ε → X × X) : Prop :=
  ∀ e, (ends e).1 ≠ (ends e).2 ∧ ∃ i a,
    IsExtreme ℝ ((m i).cell a).body (segment ℝ (ends e).1 (ends e).2)

structure PreservesEdges (m : Mesh K ι) (ends : ε → X × X) : Prop where
  occur : ∀ e, ∃ a, Occurs (m.cell a) (ends e).1 (ends e).2
  inside : ∀ e, segment ℝ (ends e).1 (ends e).2 ⊆ K
  endpoints : ∀ e, (ends e).1 ∈ K ∧ (ends e).2 ∈ K
  incident : ∀ e z, z ∈ openSegment ℝ (ends e).1 (ends e).2 →
    ∀ b, z ∈ (m.cell b).body → Occurs (m.cell b) (ends e).1 (ends e).2
  unsplit : ∀ e z, z ∈ openSegment ℝ (ends e).1 (ends e).2 →
    ∀ b, z ∉ Set.range (m.cell b).corner

theorem Mesh.preserves (m : Mesh K ι) (ends : ε → X × X)
    (h : ∀ e, ∃ a, Occurs (m.cell a) (ends e).1 (ends e).2) :
    PreservesEdges m ends := by
  have inside (e : ε) : segment ℝ (ends e).1 (ends e).2 ⊆ K := by
    obtain ⟨a, ha⟩ := h e
    exact Set.Subset.trans ((edge_iff _ _ _).mp ha).2.1 (m.subset a)
  refine ⟨h, inside, fun e => ⟨inside e (left_mem_segment ℝ _ _),
    inside e (right_mem_segment ℝ _ _)⟩, ?_, ?_⟩
  · intro e z hz b hb
    obtain ⟨a, ha⟩ := h e
    exact m.edge_transfer ha hz hb
  · intro e z hz b
    obtain ⟨a, ha⟩ := h e
    exact m.no_edge_split ha hz b

variable (m : ∀ i, Mesh (P i) (J i)) (shared : Interfaces P (localBodies m))
  (dest : ∀ x, x ∈ K ↔ ∃ i, x ∈ P i)

theorem assemble_edges (ends : ε → X × X) (cert : LocalEdges m ends) :
    PreservesEdges (assemble_cubical m shared dest) ends := by
  apply Mesh.preserves
  intro e
  obtain ⟨ne,i,a,h⟩ := cert e
  exact ⟨⟨i,a⟩, (edge_iff _ _ _).mpr ⟨ne,h⟩⟩

/-- A point private to one parent and one local cell certifies unique
    incidence with an exposed face. Every contact with the relative
    interior must contain the entire face and hence that private point. -/
theorem exposed_face (i : I) (a : J i) {F : Set X} (f : Face ((m i).cell a).body F)
    {z : X} (hz : z ∈ relativeInterior F)
    (private_parent : ∀ j, z ∈ P j → j = i)
    (private_cell : ∀ b, z ∈ ((m i).cell b).body → b = a)
    (b : Σ j, J j) :
    (relativeInterior F ∩ ((assemble_cubical m shared dest).cell b).body).Nonempty ↔
      b = ⟨i,a⟩ := by
  constructor
  · intro hit
    have whole := (assemble (cubical_layout m) shared dest).preserve_trace
      ⟨i,a⟩ f b hit
    have atB := whole.extreme.1 (relative_radial hz).member
    obtain ⟨j,c⟩ := b
    have eq := private_parent j ((m j).subset c atB)
    subst j
    exact congrArg (Sigma.mk i) (private_cell c atB)
  · rintro rfl
    exact ⟨z,hz,f.extreme.1 (relative_radial hz).member⟩

section Counts

open scoped Classical

/-- Number of incident indexed cells, counting each such cell once. -/
noncomputable def Mesh.edgeCount [Fintype ι] (s : Mesh K ι) (x y : X) : ℕ :=
  ∑ a, if Occurs (s.cell a) x y then 1 else 0

theorem Mesh.edgeCount_pos [Fintype ι] (s : Mesh K ι)
    (h : ∃ a, Occurs (s.cell a) x y) : 0 < s.edgeCount x y := by
  obtain ⟨a,ha⟩ := h
  unfold Mesh.edgeCount
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_univ _, ?_⟩
  rw [if_pos ha]
  exact Nat.zero_lt_one

variable [Fintype I] [∀ i, Fintype (J i)]

theorem assembled_edgeCount (x y : X) :
    (assemble_cubical m shared dest).edgeCount x y = ∑ i, (m i).edgeCount x y := by
  unfold Mesh.edgeCount
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  rfl

include shared dest in
/-- An assembled mesh, exact local-to-global incidence counts, and an
    additive size bound from only local edge and size certificates. -/
theorem assemble_certified (ends : ε → X × X) (cert : LocalEdges m ends)
    (cap : I → ℕ) (budget : ∀ i, Fintype.card (J i) ≤ cap i) :
    ∃ s : Mesh K (Σ i, J i),
      (∀ i a, s.cell ⟨i,a⟩ = (m i).cell a) ∧ PreservesEdges s ends ∧
      IsClosed K ∧ Fintype.card (Σ i, J i) ≤ ∑ i, cap i ∧
      ∀ e, 0 < s.edgeCount (ends e).1 (ends e).2 ∧
        s.edgeCount (ends e).1 (ends e).2 = ∑ i, (m i).edgeCount (ends e).1 (ends e).2 := by
  have keep := assemble_edges m shared dest ends cert
  have data := assemble_bounded (cubical_layout m) shared dest cap budget
  refine ⟨assemble_cubical m shared dest, fun _ _ => rfl, keep, data.2.1, data.2.2, ?_⟩
  intro e
  exact ⟨Mesh.edgeCount_pos _ (keep.occur e), assembled_edgeCount m shared dest _ _⟩

end Counts

#print axioms assemble_edges
#print axioms exposed_face
#print axioms Mesh.edgeCount_pos
#print axioms assembled_edgeCount
#print axioms assemble_certified

end PolyHex.Cubical
