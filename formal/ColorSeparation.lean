import ThinBarrier
import GlobalSeparator

/-!
# Propagation of two colors on a finite convex cover

Each color occupies a regular closed union. If two different colors
can only meet on collinear pieces, the local visibility argument
forces agreement through each regular point. Interior agreement
alone then gives global agreement under the finite exception hypothesis.
-/

namespace PolyHex.Prescribed
open Cubical Set

variable {J : Type} {S : Set X}

private def part (C : J → Set X) (P : J → Prop) : Set X :=
  {x | ∃ i, P i ∧ x ∈ C i}

private theorem part_closed [Finite J] (C : J → Set X) (cl : ∀ i, IsClosed (C i))
    (P : J → Prop) : IsClosed (part C P) := by
  have eq : part C P = ⋃ i : {i // P i}, C i.val := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨i,hp,hi⟩ => ⟨⟨i,hp⟩,hi⟩,fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩⟩
  rw [eq]
  exact isClosed_iUnion_of_finite (fun i => cl i.val)

private theorem part_regular [Finite J] (C : J → Set X) (cl : ∀ i, IsClosed (C i))
    (cv : ∀ i, Convex ℝ (C i)) (full : ∀ i, (interior (C i)).Nonempty)
    (P : J → Prop) : closure (interior (part C P)) = part C P := by
  refine Subset.antisymm (closure_minimal interior_subset (part_closed C cl P)) ?_
  rintro x ⟨i,hp,hi⟩
  have sub : C i ⊆ part C P := fun _ h => ⟨i,hp,h⟩
  obtain ⟨y,hy⟩ := full i
  have line := (cv i).openSegment_interior_self_subset_interior hy hi
  exact closure_mono (line.trans (interior_mono sub))
    (segment_subset_closure_openSegment (right_mem_segment ℝ y x))

private theorem part_cover (C : J → Set X)
    (cover : ∀ x, x ∈ S ↔ ∃ i, x ∈ C i) (L : J → Prop) :
    S = part C L ∪ part C (fun i => ¬L i) := by
  ext x
  rw [cover]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : L i
    · exact Or.inl ⟨i,h,hi⟩
    · exact Or.inr ⟨i,h,hi⟩
  · rintro (⟨i,_,hi⟩|⟨i,_,hi⟩) <;> exact ⟨i,hi⟩

private theorem part_thin [Finite J] (C : J → Set X) (L : J → Prop)
    (thin : ∀ i j, L i → ¬L j → Collinear ℝ (C i ∩ C j)) :
    Thin (part C L ∩ part C (fun i => ¬L i)) := by
  let P := {i : J // L i} × {j : J // ¬L j}
  let A (p : P) := C p.1.val ∩ C p.2.val
  refine ⟨range A,finite_range A,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact thin _ _ p.1.property p.2.property
  · rintro x ⟨⟨i,li,hi⟩,⟨j,lj,hj⟩⟩
    let p : P := (⟨i,li⟩,⟨j,lj⟩)
    exact mem_sUnion.mpr ⟨A p,mem_range_self p,hi,hj⟩

theorem local_colors [Finite J] (C : J → Set X) (cl : ∀ i, IsClosed (C i))
    (cv : ∀ i, Convex ℝ (C i)) (full : ∀ i, (interior (C i)).Nonempty)
    (cover : ∀ x, x ∈ S ↔ ∃ i, x ∈ C i) (L : J → Prop)
    (thin : ∀ i j, L i → ¬L j → Collinear ℝ (C i ∩ C j))
    {x : X} (loc : LocalKernel S x) (i j : J) (hi : x ∈ C i) (hj : x ∈ C j) :
    L i ↔ L j := by
  have free := no_local_separator (part_closed C cl L) (part_closed C cl _)
    (part_regular C cl cv full _) (part_regular C cl cv full _)
    (part_cover C cover L) (part_thin C L thin) loc
  exact ⟨fun h => by_contra fun n => free ⟨⟨i,h,hi⟩,⟨j,n,hj⟩⟩,
    fun h => by_contra fun n => free ⟨⟨j,h,hj⟩,⟨i,n,hi⟩⟩⟩

theorem global_colors [Finite J] (C : J → Set X) (cl : ∀ i, IsClosed (C i))
    (cv : ∀ i, Convex ℝ (C i)) (full : ∀ i, (interior (C i)).Nonempty)
    (cover : ∀ x, x ∈ S ↔ ∃ i, x ∈ C i) (L : J → Prop)
    (d : Domain S) (fin : {x ∈ S | ¬LocalKernel S x}.Finite)
    (same : ∀ x ∈ interior S, ∀ i j, x ∈ C i → x ∈ C j → (L i ↔ L j))
    (i j : J) : L i ↔ L j := by
  have free : ∀ x ∈ interior S, x ∉ part C L ∩ part C (fun i => ¬L i) := by
    rintro x hx ⟨⟨a,ha,xa⟩,⟨b,hb,xb⟩⟩
    exact hb ((same x hx a b xa xb).mp ha)
  have none (P : J → Prop) (e : part C P = ∅) (k : J) : ¬ P k := by
    intro h
    obtain ⟨x,hx⟩ := full k
    have hit : x ∈ part C P := ⟨k,h,interior_subset hx⟩
    rw [e] at hit
    exact hit.elim
  rcases frontier_separator d (part_closed C cl L) (part_closed C cl _)
    (part_regular C cl cv full _) (part_regular C cl cv full _)
    (part_cover C cover L) fin free with left|right
  · exact iff_of_false (none _ left i) (none _ left j)
  · exact iff_of_true (by_contra (none _ right i)) (by_contra (none _ right j))

#print axioms local_colors
#print axioms global_colors

end PolyHex.Prescribed
