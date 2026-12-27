import CenterContact
import CoarseMesh

/-!
# Selective subdivision of the tetrahedral regions

Any predicate on the retained tetrahedra selects which ones to split.
A pyramid or an unselected tetrahedron has one piece, indexed by zero.
For a split tetrahedron the index is the original omitted vertex.
-/

namespace PolyHex.Prescribed.Peaks
open Set Cubical CenterSplit
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  (split : p.Leftover → Prop)

abbrev Cut (i : p.Index) : Prop := Sum.elim (fun _ => False) split i

abbrev Part := {d : p.Index × Fin 4 // p.Cut split d.1 ∨ d.2 = 0}

def part (i : p.Index) (a : Fin 4) : p.Part split := by
  classical
  exact if h : p.Cut split i then ⟨(i,a),Or.inl h⟩ else ⟨(i,0),Or.inr rfl⟩

theorem part_parent (i : p.Index) (a : Fin 4) : (p.part split i a).val.1 = i := by
  unfold part
  split <;> rfl

theorem part_slot {i : p.Index} (hi : p.Cut split i) (a : Fin 4) :
    (p.part split i a).val.2 = a := by
  rw [part,dif_pos hi]

theorem part_zero {i : p.Index} (hi : ¬ p.Cut split i) (a : Fin 4) :
    (p.part split i a).val.2 = 0 := by
  rw [part,dif_neg hi]

theorem part_restore (d : p.Part split) : p.part split d.val.1 d.val.2 = d := by
  apply Subtype.ext
  refine Prod.ext (p.part_parent split _ _) ?_
  by_cases h : p.Cut split d.val.1
  · exact p.part_slot split h _
  · exact (p.part_zero split h _).trans ((d.property.resolve_left h).symm)

theorem piece_count : Nat.card (p.Part split) ≤ 4 * Nat.card p.Index := by
  have le := Nat.card_le_card_of_injective
    (fun d : p.Part split => d.val) Subtype.val_injective
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin 4),Fintype.card_fin,mul_comm] at le
  exact le

def port_vertices (i : p.Leftover) (a : Fin 4) : Fin 4 → X := by
  classical
  let w := r.vertices i.val
  exact if split i then insertTet w (center w) a else w

def piece (d : p.Part split) : Set X :=
  Sum.elim (fun f => peak (z f) (Q.quad f).body)
    (fun i => Tet (p.port_vertices split i d.val.2)) d.val.1

theorem peak_piece (f : Fin F) (a : Fin 4) :
    p.piece split (p.part split (.inl f) a) = peak (z f) (Q.quad f).body := by
  rw [piece,p.part_parent]
  rfl

variable {i : p.Leftover}

theorem port_vertices_split (hi : split i) (a : Fin 4) :
    p.port_vertices split i a = insertTet (r.vertices i.val) (center (r.vertices i.val)) a := by
  simp only [port_vertices,if_pos hi]

theorem port_vertices_unsplit (hi : ¬ split i) (a : Fin 4) :
    p.port_vertices split i a = r.vertices i.val := by
  simp only [port_vertices,if_neg hi]

theorem port_body (i : p.Leftover) (a : Fin 4) :
    p.piece split (p.part split (.inr i) a) = Tet (p.port_vertices split i a) := by
  rw [piece,p.part_parent]
  change Tet (p.port_vertices split i (p.part split (.inr i) a).val.2) = _
  by_cases h : split i
  · rw [p.part_slot split (i := .inr i) h]
  · rw [p.port_vertices_unsplit split h,p.port_vertices_unsplit split h]

theorem port_split (hi : split i) (a : Fin 4) :
    p.piece split (p.part split (.inr i) a) =
      Tet (insertTet (r.vertices i.val) (center (r.vertices i.val)) a) := by
  rw [p.port_body,p.port_vertices_split split hi]

theorem port_unsplit (hi : ¬ split i) (a : Fin 4) :
    p.piece split (p.part split (.inr i) a) = Tet (r.vertices i.val) := by
  rw [p.port_body,p.port_vertices_unsplit split hi]

theorem port_independent (i : p.Leftover) (a : Fin 4) :
    AffineIndependent ℝ (p.port_vertices split i a) := by
  by_cases h : split i
  · rw [p.port_vertices_split split h]
    exact independent (r.independent i.val) (center_mem (r.independent i.val)) a
  · rw [p.port_vertices_unsplit split h]
    exact r.independent i.val

theorem port_rational (hr : r.Rational) (i : p.Leftover) (a j : Fin 4) :
    RationalPoint (p.port_vertices split i a j) := by
  by_cases h : split i
  · rw [p.port_vertices_split split h]
    exact CenterSplit.rational (hr i.val) (center_rat (hr i.val)) a j
  · rw [p.port_vertices_unsplit split h]
    exact hr i.val j

theorem port_facet (i : p.Leftover) (a : Fin 4) :
    Facet (p.piece split (p.part split (.inr i) a)) (opposite (r.vertices i.val) a) := by
  by_cases h : split i
  · rw [p.port_split split h]
    exact outer (r.independent i.val) (center_mem (r.independent i.val)) a
  · rw [p.port_unsplit split h]
    exact opposite_facet (r.independent i.val) a

theorem port_inner (hi : split i) {a b : Fin 4} (hab : a ≠ b) :
    Facet (p.piece split (p.part split (.inr i) a))
      (p.piece split (p.part split (.inr i) a) ∩ p.piece split (p.part split (.inr i) b)) ∧
    Facet (p.piece split (p.part split (.inr i) b))
      (p.piece split (p.part split (.inr i) a) ∩ p.piece split (p.part split (.inr i) b)) := by
  rw [p.port_split split hi,p.port_split split hi]
  exact CenterSplit.inner (r.independent i.val) (center_mem (r.independent i.val)) hab

theorem piece_cases (d : p.Part split) :
    p.piece split d = p.region d.val.1 ∨
    ∃ i : p.Leftover, d.val.1 = .inr i ∧ split i ∧
      p.piece split d =
        Tet (insertTet (r.vertices i.val) (center (r.vertices i.val)) d.val.2) := by
  rcases d with ⟨⟨f|j,a⟩,h⟩
  · exact Or.inl rfl
  · change Tet (p.port_vertices split j a) = _ ∨ _
    by_cases cut : split j
    · exact Or.inr ⟨j,rfl,cut,congrArg Tet (p.port_vertices_split split cut a)⟩
    · exact Or.inl (congrArg Tet (p.port_vertices_unsplit split cut a))

theorem piece_sub (d : p.Part split) : p.piece split d ⊆ p.region d.val.1 := by
  rcases p.piece_cases split d with h | ⟨j,ej,_,eq⟩
  · exact h.subset
  rw [eq,ej]
  exact CenterSplit.subset (r.independent j.val) (center_mem (r.independent j.val)) _

theorem piece_convex (d : p.Part split) : Convex ℝ (p.piece split d) := by
  rcases p.piece_cases split d with h | ⟨j,_,_,eq⟩
  · rw [h]
    exact p.convex _
  rw [eq]
  exact convex_convexHull ℝ _

theorem piece_compact (d : p.Part split) : IsCompact (p.piece split d) := by
  rcases p.piece_cases split d with h | ⟨j,_,_,eq⟩
  · rw [h]
    exact p.compact _
  rw [eq]
  exact (finite_range _).isCompact_convexHull

theorem piece_interior (d : p.Part split) : (interior (p.piece split d)).Nonempty := by
  rcases p.piece_cases split d with h | ⟨j,_,_,eq⟩
  · rw [h]
    exact p.interior_nonempty _
  rw [eq]
  exact ⟨_,center_mem (independent (r.independent j.val)
    (center_mem (r.independent j.val)) _)⟩

theorem piece_cover (x : X) : x ∈ K ↔ ∃ d, x ∈ p.piece split d := by
  rw [p.cover]
  constructor
  · rintro ⟨f|j,h⟩
    · exact ⟨p.part split (.inl f) 0,(p.peak_piece split f 0).symm.subset h⟩
    by_cases cut : split j
    · have ind := r.independent j.val
      obtain ⟨a,ha⟩ := (CenterSplit.cover ind (center_mem ind) x).mp h
      exact ⟨p.part split (.inr j) a,(p.port_split split cut a).symm.subset ha⟩
    · exact ⟨p.part split (.inr j) 0,(p.port_unsplit split cut 0).symm.subset h⟩
  · rintro ⟨d,hd⟩
    exact ⟨d.val.1,p.piece_sub split d hd⟩

theorem piece_injective : Function.Injective (p.piece split) := by
  intro d e eq
  obtain ⟨x,hx⟩ := p.piece_interior split d
  have same : d.val.1 = e.val.1 := (p.private_point d.val.1 x
    (interior_mono (p.piece_sub split d) hx) e.val.1
    (p.piece_sub split e (eq.subset (interior_subset hx)))).symm
  by_cases cut : p.Cut split d.val.1
  · have ex : ∃ j : p.Leftover, d.val.1 = .inr j ∧ split j := by
      generalize d.val.1 = i at cut ⊢
      cases i with
      | inl f => exact False.elim cut
      | inr j => exact ⟨j,rfl,cut⟩
    obtain ⟨j,ej,hj⟩ := ex
    have es := same.symm.trans ej
    have L := p.part_restore split d
    have R := p.part_restore split e
    rw [ej] at L
    rw [es] at R
    have A := p.port_split split hj d.val.2
    have B := p.port_split split hj e.val.2
    rw [L] at A
    rw [R] at B
    have ind := r.independent j.val
    exact Subtype.ext (Prod.ext same (CenterSplit.injective ind (center_mem ind)
      (A.symm.trans (eq.trans B))))
  · have no : ¬ p.Cut split e.val.1 := same ▸ cut
    exact Subtype.ext (Prod.ext same
      ((d.property.resolve_left cut).trans (e.property.resolve_left no).symm))

theorem piece_meet (d e : p.Part split) :
    IsExtreme ℝ (p.piece split d) (p.piece split d ∩ p.piece split e) := by
  have de := p.meet d.val.1 e.val.1
  have ed := p.meet e.val.1 d.val.1
  have s := p.piece_sub split d
  rcases p.piece_cases split e with he|⟨j,ej,hj,he⟩
  · rw [he]
    exact face_trace de s
  rw [he]
  have ind := r.independent j.val
  have c := center_mem ind
  by_cases eq : d.val.1 = e.val.1
  · have L := p.part_restore split d
    rw [eq,ej] at L
    have A := p.port_split split hj d.val.2
    rw [L] at A
    rw [A]
    exact insertTet_contact ind (interior_subset c) _ _
      (miss ind c _) (miss ind c _)
  · have ne : p.region e.val.1 ≠ p.region d.val.1 :=
      fun h => eq (p.region_injective h).symm
    rw [ej] at de ed ne
    exact face_trace (mixed_contact ind c ed de ne e.val.2).2 s

#print axioms piece_cases
#print axioms piece_sub
#print axioms piece_convex
#print axioms piece_compact
#print axioms piece_interior
#print axioms piece_cover
#print axioms piece_injective
#print axioms piece_meet
#print axioms part_parent
#print axioms part_slot
#print axioms part_zero
#print axioms part_restore
#print axioms piece_count
#print axioms peak_piece
#print axioms port_vertices_split
#print axioms port_vertices_unsplit
#print axioms port_body
#print axioms port_split
#print axioms port_unsplit
#print axioms port_independent
#print axioms port_rational
#print axioms port_facet
#print axioms port_inner

end
end PolyHex.Prescribed.Peaks
