import HullVertices
import Cone

/-!
# Intersections of barycentric flag simplices

The argument works for flags of arbitrary finite length. When the largest
faces differ, one can remove a vertex outside the other face. When the
largest faces agree, rays from their common center meet the two smaller
simplices at the same parameter, even in positive codimension.
-/

namespace PolyHex.FlagContact
open Cubical Prescribed Set
noncomputable section

variable {n m : ℕ} {S T E F : Set X} {c : Set X → X}

/-- The geometric data needed by the intersection argument. -/
structure Chain (c : Set X → X) (S : Set X) (A : Fin n → Set X) : Prop where
  convex : ∀ i, Convex ℝ (A i)
  extreme : ∀ i, IsExtreme ℝ S (A i)
  strict : ∀ i j, i < j → A j ⊂ A i
  radial : ∀ i, Gluing.Radial Assembly.seg (A i) (c (A i))

def nodes (c : Set X → X) (A : Fin n → Set X) : Set X :=
  range fun i => c (A i)

def drop (A : Fin (n+1) → Set X) : Fin n → Set X := fun i => A i.succ

theorem Chain.drop {A : Fin (n+1) → Set X} (h : Chain c S A) :
    Chain c S (FlagContact.drop A) where
  convex i := h.convex i.succ
  extreme i := h.extreme i.succ
  strict i j hij := h.strict i.succ j.succ (Nat.succ_lt_succ hij)
  radial i := h.radial i.succ

theorem nodes_eq (c : Set X → X) (A : Fin (n+1) → Set X) :
    nodes c A = insert (c (A 0)) (nodes c (drop A)) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact mem_insert _ _
    | succ i => exact mem_insert_iff.mpr (.inr ⟨i,rfl⟩)
  · intro hx
    rcases mem_insert_iff.mp hx with rfl | ⟨i,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,rfl⟩

theorem tail_sub (c : Set X → X) (A : Fin (n+1) → Set X) :
    nodes c (drop A) ⊆ nodes c A := by
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ,rfl⟩

theorem cone_hull (z : X) (E : Set X) :
    Cone.cone z (convexHull ℝ E) = convexHull ℝ (insert z E) := by
  rw [Cone.cone_hull _ (convex_convexHull _ _)]
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull _ _))
    (convexHull_mono (insert_subset_insert (subset_convexHull _ _)))
  exact insert_subset_iff.mpr ⟨subset_convexHull _ _ (mem_insert _ _),
    convexHull_mono (subset_insert _ _)⟩

theorem hull_eq (c : Set X → X) (A : Fin (n+1) → Set X) :
    convexHull ℝ (nodes c A) = Cone.cone (c (A 0)) (convexHull ℝ (nodes c (drop A))) := by
  rw [cone_hull, nodes_eq c A]

theorem hull_sub {A : Fin (n+1) → Set X} (h : Chain c S A) :
    convexHull ℝ (nodes c A) ⊆ A 0 := by
  refine convexHull_min ?_ (h.convex 0)
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero => exact (h.radial 0).member
  | succ i => exact (h.strict 0 i.succ i.succ_pos).1 (h.radial i.succ).member

theorem tail_hull_sub {A : Fin (n+1) → Set X} (h : Chain c S A) :
    convexHull ℝ (nodes c (drop A)) ⊆ A 0 :=
  (convexHull_mono (tail_sub _ _)).trans (hull_sub h)

/-- Subfaces inherit contacts even across different parent cells. -/
theorem contact_down (st : IsExtreme ℝ S (S ∩ T))
    (e : IsExtreme ℝ S E) (f : IsExtreme ℝ T F) :
    IsExtreme ℝ E (E ∩ F) := by
  refine ⟨inter_subset_left, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨h1,h2⟩ := st.2 (e.1 hx) (e.1 hy) ⟨e.1 hz.1,f.1 hz.2⟩ hseg
  obtain ⟨h3,h4⟩ := f.2 h1.2 h2.2 hz.2 hseg
  exact ⟨⟨hx,h3⟩,⟨hy,h4⟩⟩

theorem center_forces {z : X} (rad : Gluing.Radial Assembly.seg E z)
    (ex : IsExtreme ℝ E (E ∩ F)) (hit : z ∈ F) : E ⊆ F := by
  intro x hx
  rcases rad.extend x hx with rfl|⟨y,hy,seg⟩
  · exact hit
  · exact (ex.2 hx hy ⟨rad.member,hit⟩ seg).1.2

private theorem ray_between {z d : X} {s t : ℝ} (hs : 0 < s) (hlt : s < t) :
    Cone.ray z d s ∈ openSegment ℝ z (Cone.ray z d t) := by
  have ht := hs.trans hlt
  rw [openSegment_eq_image']
  exact ⟨s/t,⟨div_pos hs ht,(div_lt_one ht).mpr hlt⟩,
    by simp only [Cone.ray,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht.ne']⟩

/-- If the head center is absent from a face, the intersection lies in
    the simplex obtained by deleting this center. -/
theorem discard {A : Fin (n+1) → Set X} (h : Chain c S A)
    (ex : IsExtreme ℝ (A 0) (A 0 ∩ F)) (miss : ¬ A 0 ⊆ F)
    {x : X} (hx : x ∈ convexHull ℝ (nodes c A)) (hf : x ∈ F) :
    x ∈ convexHull ℝ (nodes c (drop A)) := by
  let z := c (A 0)
  have hz : z ∉ F := fun hit => miss (center_forces (h.radial 0) ex hit)
  have ne : x ≠ z := fun e => hz (e ▸ hf)
  have h0 := hull_sub h hx
  rw [hull_eq] at hx
  obtain ⟨t,ht,base⟩ := (Cone.mem_cone ne).mp hx
  rcases ht.eq_or_lt with eq|lt
  · rw [← eq, Cone.ray, one_smul, add_sub_cancel] at base
    exact base
  · have seg : x ∈ openSegment ℝ z (Cone.ray z (x-z) t) := by
      have q := ray_between (z := z) (d := x-z) zero_lt_one lt
      simpa only [Cone.ray,one_smul,add_sub_cancel] using q
    exact (hz (ex.2 (h.radial 0).member (tail_hull_sub h base) ⟨h0,hf⟩ seg).1.2).elim

/-- A ray through the tail simplex cannot continue inside the head face.
    This uses the first proper subface, so no ambient interior is required. -/
theorem ray_last {A : Fin (n+1) → Set X} (h : Chain c S A)
    {d : X} {s t : ℝ} (hs : 0 < s)
    (base : Cone.ray (c (A 0)) d s ∈ convexHull ℝ (nodes c (drop A)))
    (ht : Cone.ray (c (A 0)) d t ∈ A 0) : t ≤ s := by
  cases n with
  | zero =>
    simp only [nodes,range_eq_empty,convexHull_empty] at base
    exact False.elim base
  | succ n =>
    let i : Fin (n+1+1) := Fin.succ 0
    have hi := h.strict 0 i (Fin.succ_pos 0)
    have ex := (h.extreme i).mono (h.extreme 0).1 hi.1
    have hit : Cone.ray (c (A 0)) d s ∈ A i := hull_sub h.drop base
    apply le_of_not_gt
    intro lt
    have hc := (ex.2 (h.radial 0).member ht hit (ray_between hs lt)).1
    apply hi.2
    intro x hx
    rcases (h.radial 0).extend x hx with eq|⟨y,hy,seg⟩
    · exact eq.symm ▸ hc
    · exact (ex.2 hx hy hc seg).1

/-- Cones with a common head intersect exactly over the overlap of their
    bases. The apex is included even if a base is empty. -/
theorem shared_head {A : Fin (n+1) → Set X} {B : Fin (m+1) → Set X}
    (hA : Chain c S A) (hB : Chain c T B) (eq : A 0 = B 0) :
    convexHull ℝ (nodes c A) ∩ convexHull ℝ (nodes c B) =
      Cone.cone (c (A 0)) (convexHull ℝ (nodes c (drop A)) ∩
        convexHull ℝ (nodes c (drop B))) := by
  rw [hull_eq c A,hull_eq c B,← eq]
  refine Subset.antisymm ?_ (subset_inter (Cone.cone_mono inter_subset_left)
    (Cone.cone_mono inter_subset_right))
  rintro x ⟨ha,hb⟩
  by_cases e : x = c (A 0)
  · exact e.symm ▸ Cone.apex _ _
  obtain ⟨s,hs,pa⟩ := (Cone.mem_cone e).mp ha
  obtain ⟨t,ht,pb⟩ := (Cone.mem_cone e).mp hb
  have le : t ≤ s := ray_last hA (zero_lt_one.trans_le hs) pa
    (by rw [eq] at pb ⊢; exact tail_hull_sub hB pb)
  have ge : s ≤ t := by
    rw [eq] at pa pb
    exact ray_last hB (zero_lt_one.trans_le ht) pb (by
      rw [← eq] at pa ⊢
      exact tail_hull_sub hA pa)
  exact (Cone.mem_cone e).mpr ⟨s,hs,pa,(le_antisymm le ge) ▸ pb⟩

/-- Both flags use the same center for a given face. There is no need to
    require identical lengths, or that a first face be the whole parent. -/
theorem inter_sub (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S))
    {A : Fin n → Set X} {B : Fin m → Set X} (hA : Chain c S A) (hB : Chain c T B) :
    convexHull ℝ (nodes c A) ∩ convexHull ℝ (nodes c B) ⊆
      convexHull ℝ (nodes c A ∩ nodes c B) := by
  induction n generalizing m with
  | zero => simp [nodes]
  | succ n ihA =>
    induction m with
    | zero => simp [nodes]
    | succ m ihB =>
      by_cases ab : A 0 ⊆ B 0
      · by_cases ba : B 0 ⊆ A 0
        · have eq := Subset.antisymm ab ba
          rw [shared_head hA hB eq]
          refine (Cone.cone_mono (ihA hA.drop hB.drop)).trans ?_
          rw [cone_hull]
          refine convexHull_mono (insert_subset_iff.mpr ⟨?_,
            inter_subset_inter (tail_sub c A) (tail_sub c B)⟩)
          exact ⟨⟨0,rfl⟩,⟨0,congrArg c eq.symm⟩⟩
        · rintro x ⟨ha,hb⟩
          have ex := contact_down ts (hB.extreme 0) (hA.extreme 0)
          have smaller := discard hB ex ba hb (hull_sub hA ha)
          exact convexHull_mono (inter_subset_inter Subset.rfl (tail_sub c B))
            (ihB hB.drop ⟨ha,smaller⟩)
      · rintro x ⟨ha,hb⟩
        have ex := contact_down st (hA.extreme 0) (hB.extreme 0)
        have smaller := discard hA ex ab ha (hull_sub hB hb)
        exact convexHull_mono (inter_subset_inter (tail_sub c A) Subset.rfl)
          (ihA hA.drop hB ⟨smaller,hb⟩)

theorem chain_inter (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S))
    {A : Fin n → Set X} {B : Fin m → Set X} (hA : Chain c S A) (hB : Chain c T B) :
    convexHull ℝ (nodes c A) ∩ convexHull ℝ (nodes c B) =
      convexHull ℝ (nodes c A ∩ nodes c B) :=
  Subset.antisymm (inter_sub st ts hA hB) (subset_inter
    (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))

/-- The convex hull of a subset of the vertices of a simplex is a face. -/
theorem vertex_face {v : Fin n → X} (hind : AffineIndependent ℝ v)
    {W : Set X} (sub : W ⊆ range v) :
    IsExtreme ℝ (convexHull ℝ (range v)) (convexHull ℝ W) := by
  have ex := StellarMap.eval_extreme hind Subset.rfl (Stellar.face_extreme (v ⁻¹' W))
  rwa [StellarMap.eval_simplex,StellarMap.eval_face,image_preimage_eq_of_subset sub] at ex

#print axioms discard
#print axioms ray_last
#print axioms shared_head
#print axioms chain_inter
#print axioms vertex_face

/-- Radiality inside both faces and the contact hypotheses recover the
    underlying faces from any coincidence of centers. -/
theorem center_eq_iff (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S))
    {A : Fin n → Set X} {B : Fin m → Set X} (hA : Chain c S A) (hB : Chain c T B)
    (i : Fin n) (j : Fin m) : c (A i) = c (B j) ↔ A i = B j := by
  refine ⟨fun eq => Subset.antisymm ?_ ?_,congrArg c⟩
  · exact center_forces (hA.radial i) (contact_down st (hA.extreme i) (hB.extreme j))
      (eq.symm ▸ (hB.radial j).member)
  · exact center_forces (hB.radial j) (contact_down ts (hB.extreme j) (hA.extreme i))
      (eq ▸ (hA.radial i).member)

/-- In particular there are no accidental common centers from distinct faces. -/
theorem common_nodes (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S))
    {A : Fin n → Set X} {B : Fin m → Set X} (hA : Chain c S A) (hB : Chain c T B) :
    nodes c A ∩ nodes c B = c '' (range A ∩ range B) := by
  ext x
  constructor
  · rintro ⟨⟨i,rfl⟩,⟨j,he⟩⟩
    exact ⟨A i,⟨⟨i,rfl⟩,⟨j,((center_eq_iff st ts hA hB i j).mp he.symm).symm⟩⟩,rfl⟩
  · rintro ⟨E,⟨⟨i,hi⟩,⟨j,hj⟩⟩,rfl⟩
    exact ⟨⟨i,congrArg c hi⟩,⟨j,congrArg c hj⟩⟩

theorem simplex_vertices {v : Fin n → X} (hind : AffineIndependent ℝ v) :
    (convexHull ℝ (range v)).extremePoints ℝ = range v := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have h := vertex_face hind (singleton_subset_iff.mpr hx)
  rw [convexHull_singleton] at h
  exact isExtreme_singleton.mp h

/-- The extreme points of the simplex recover its centers, then its faces.
    Strict descent fixes the order of these faces. -/
theorem chain_unique (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S))
    {A B : Fin n → Set X} (hA : Chain c S A) (hB : Chain c T B)
    (a : AffineIndependent ℝ (fun i => c (A i)))
    (b : AffineIndependent ℝ (fun i => c (B i)))
    (eq : convexHull ℝ (nodes c A) = convexHull ℝ (nodes c B)) : A = B := by
  have same : nodes c A = nodes c B := (simplex_vertices a).symm.trans
    ((congrArg (fun C : Set X => C.extremePoints ℝ) eq).trans (simplex_vertices b))
  have sa : StrictAnti A := fun i j lt => hA.strict i j lt
  have sb : StrictAnti B := fun i j lt => hB.strict i j lt
  apply (sa.range_inj sb).mp
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    have hit : c (A i) ∈ nodes c B := same ▸ (show c (A i) ∈ nodes c A from ⟨i,rfl⟩)
    obtain ⟨j,he⟩ := hit
    exact ⟨j,((center_eq_iff st ts hA hB i j).mp he.symm).symm⟩
  · rintro _ ⟨j,rfl⟩
    have hit : c (B j) ∈ nodes c A := same.symm ▸ (show c (B j) ∈ nodes c B from ⟨j,rfl⟩)
    obtain ⟨i,he⟩ := hit
    exact ⟨i,(center_eq_iff st ts hA hB i j).mp he⟩

#print axioms center_eq_iff
#print axioms common_nodes
#print axioms simplex_vertices
#print axioms chain_unique

open HullVertices

theorem centered_chain {A : Fin n → Set X} (hS : IsCompact S) (cS : Convex ℝ S)
    (fS : (S.extremePoints ℝ).Finite) (hA : Flag S A) : Chain center S A where
  convex := hA.convex
  extreme := hA.extreme
  strict := hA.strict
  radial i := center_radial (face_compact hS cS fS (hA.convex i) (hA.extreme i))
    (hA.convex i) (fS.subset (hA.extreme i).extremePoints_subset_extremePoints)
    (hA.nonempty i)

variable (hS : IsCompact S) (cS : Convex ℝ S) (fS : (S.extremePoints ℝ).Finite)
  (hT : IsCompact T) (cT : Convex ℝ T) (fT : (T.extremePoints ℝ).Finite)
  (st : IsExtreme ℝ S (S ∩ T)) (ts : IsExtreme ℝ T (T ∩ S))

include hS cS fS hT cT fT st ts

/-- The two closed simplices intersect in exactly the hull of the centers
    belonging to both flags, including the empty intersection. -/
theorem inter_eq {A : Fin n → Set X} {B : Fin m → Set X}
    (hA : Flag S A) (hB : Flag T B) :
    convexHull ℝ (range fun i => center (A i)) ∩ convexHull ℝ (range fun j => center (B j)) =
      convexHull ℝ ((range fun i => center (A i)) ∩ range fun j => center (B j)) :=
  chain_inter st ts (centered_chain hS cS fS hA) (centered_chain hT cT fT hB)

#print axioms centered_chain
#print axioms inter_eq

/-- A version indexed by the actual common geometric faces. -/
theorem inter_faces {A : Fin n → Set X} {B : Fin m → Set X}
    (hA : Flag S A) (hB : Flag T B) :
    convexHull ℝ (range fun i => center (A i)) ∩ convexHull ℝ (range fun j => center (B j)) =
      convexHull ℝ (center '' (range A ∩ range B)) := by
  have a := centered_chain hS cS fS hA
  have b := centered_chain hT cT fT hB
  exact (chain_inter st ts a b).trans (congrArg (convexHull ℝ) (common_nodes st ts a b))

#print axioms inter_faces

theorem flag_contact {A : Fin n → Set X} {B : Fin m → Set X}
    (hA : Flag S A) (hB : Flag T B) :
    IsExtreme ℝ (convexHull ℝ (range fun i => center (A i)))
      (convexHull ℝ (range fun i => center (A i)) ∩
        convexHull ℝ (range fun j => center (B j))) := by
  rw [inter_eq hS cS fS hT cT fT st ts hA hB]
  exact vertex_face (flag_independent hS cS fS hA) inter_subset_left

/-- The contact statement in the precise form used by Prescribed.Compatible. -/
theorem contact {A B : Fin 4 → Set X} (hA : Flag S A) (hB : Flag T B) :
    IsExtreme ℝ (Tet fun i => center (A i))
      ((Tet fun i => center (A i)) ∩ Tet fun j => center (B j)) :=
  flag_contact hS cS fS hT cT fT st ts hA hB

theorem flag_unique {A B : Fin n → Set X} (hA : Flag S A) (hB : Flag T B)
    (eq : convexHull ℝ (range fun i => center (A i)) =
      convexHull ℝ (range fun j => center (B j))) : A = B :=
  chain_unique st ts (centered_chain hS cS fS hA) (centered_chain hT cT fT hB)
    (flag_independent hS cS fS hA) (flag_independent hT cT fT hB) eq

/-- The tetrahedron determines the ordered flag, even across parent cells. -/
theorem unique {A B : Fin 4 → Set X} (hA : Flag S A) (hB : Flag T B)
    (eq : (Tet fun i => center (A i)) = Tet fun j => center (B j)) : A = B :=
  flag_unique hS cS fS hT cT fT st ts hA hB eq

#print axioms flag_contact
#print axioms contact
#print axioms flag_unique
#print axioms unique

end
end PolyHex.FlagContact
