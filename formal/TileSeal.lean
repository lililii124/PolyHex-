import TileData
import TriBudget
import FacetGeometry

/-!
# Certifying the four triangle contacts of an integer tetrahedron

A boundary certificate puts the three vertices on a supporting plane
of the parent with at least one parent point strictly above that plane.
For an internal face the other block must contain all three vertices
and omit the fourth. The caller supplies membership of the neighbors
and containment of the tetrahedron in the parent hull.
-/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

noncomputable def hull (pts : List Point) (k : ℤ) :=
  convexHull ℝ ((fun p : Point => p.real k) '' {x | x ∈ pts})

private def every4 (f : Fin 4 → Bool) : Bool := f 0 && f 1 && f 2 && f 3

private theorem every4_at {f : Fin 4 → Bool} (h : every4 f = true) (i : Fin 4) :
    f i = true := by
  simp only [every4,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private def triangle (a : Block) (i : Fin 4) (f : Point → Bool) : Bool :=
  every4 (fun j => decide (j = i) || f (a.get j))

private theorem triangle_at {a : Block} {i j : Fin 4} {f : Point → Bool}
    (h : triangle a i f = true) (ne : j ≠ i) : f (a.get j) = true := by
  unfold triangle at h
  simpa only [Bool.or_eq_true,decide_eq_true_eq,ne,false_or] using every4_at h j

def checkFace (pts : List Point) (a : Block) (i : Fin 4) (L : Option Plane)
    (b : Block) : Bool :=
  match L with
  | some P =>
    pts.all (fun x => decide (0 ≤ P.value x)) &&
    pts.any (fun x => decide (0 < P.value x)) &&
    triangle a i (fun x => decide (P.value x = 0))
  | none => !(b.has (a.get i)) && triangle a i b.has

def sealed (pts : List Point) (a : Block) (cuts : Fin 4 → Option Plane)
    (adj : Fin 4 → Block) : Bool :=
  every4 (fun i => checkFace pts a i (cuts i) (adj i))

private theorem support_boundary {H : Set X} {L : X →ₗ[ℝ] ℝ} {d : ℝ}
    (low : H ⊆ {x | d ≤ L x}) {y : X} (pos : d < L y)
    {x : X} (mem : x ∈ H) (eq : L x = d) : x ∈ frontier H := by
  refine ⟨subset_closure mem,?_⟩
  intro inside
  obtain ⟨w,hw,α,β,_,hb,tot,rfl⟩ :=
    FacetGeometry.near_point isOpen_interior inside (x + x - y)
  have weak : d ≤ L (α • x + β • (x + x - y)) := low (interior_subset hw)
  rw [map_add,map_smul,map_smul,map_sub,map_add,smul_eq_mul,smul_eq_mul,eq] at weak
  have strict : β * (d + d - L y) < β * d := mul_lt_mul_of_pos_left (by linarith) hb
  have one : α * d + β * d = d := by rw [← add_mul,tot,one_mul]
  exact (not_lt_of_ge weak) ((add_lt_add_of_le_of_lt (le_refl (α * d)) strict).trans_eq one)

theorem boundary_face {pts : List Point} {a : Block} {k : ℤ}
    (hk : 0 < k) (inside : Tet (a.real k) ⊆ hull pts k)
    {i : Fin 4} {P : Plane} {b : Block}
    (h : checkFace pts a i (some P) b = true) :
    opposite (a.real k) i ⊆ frontier (hull pts k) := by
  simp only [checkFace,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨weak,⟨y,_,pos⟩⟩,face⟩ := h
  have low : hull pts k ⊆ {x | P.rhs k ≤ P.cut x} := by
    apply convexHull_min _ (convex_halfSpace_ge P.cut.isLinear _)
    rintro _ ⟨p,hp,rfl⟩
    rcases (weak p hp).eq_or_lt with eq|lt
    · exact (P.zero eq.symm).ge
    · exact (P.gt hk lt).le
  have tight : opposite (a.real k) i ⊆ {x | P.cut x = P.rhs k} := by
    apply convexHull_min _ (convex_hyperplane P.cut.isLinear _)
    rintro _ ⟨j,⟨_,ne⟩,rfl⟩
    rw [a.at_get]
    exact P.zero (of_decide_eq_true (triangle_at face ne))
  have sub : opposite (a.real k) i ⊆ Tet (a.real k) :=
    convexHull_mono (image_subset_range _ _)
  exact fun _ hx => support_boundary low (P.gt hk pos) (inside (sub hx)) (tight hx)

theorem adjacent_face {pts : List Point} {a b : Block} {i : Fin 4}
    (h : checkFace pts a i none b = true) (k : ℤ) :
    b ≠ a ∧ opposite (a.real k) i ⊆ Tet (b.real k) := by
  simp only [checkFace,Bool.and_eq_true] at h
  constructor
  · rintro rfl
    have has := (b.has_iff (b.get i)).mpr ⟨i,rfl⟩
    have bad := h.1
    rw [has] at bad
    exact Bool.false_ne_true bad
  · apply convexHull_mono
    rintro _ ⟨j,⟨_,ne⟩,rfl⟩
    rw [a.at_get]
    exact b.has_mem (triangle_at h.2 ne) k

theorem sealed_sound {pts : List Point} {ts : List Block} {a : Block} {k : ℤ}
    (hk : 0 < k) {cuts adj} (h : sealed pts a cuts adj = true)
    (mem : ∀ i, cuts i = none → adj i ∈ ts)
    (inside : Tet (a.real k) ⊆ hull pts k) (i : Fin 4) :
    opposite (a.real k) i ⊆ frontier (hull pts k) ∨
    ∃ b ∈ ts, b ≠ a ∧ opposite (a.real k) i ⊆ Tet (b.real k) := by
  unfold sealed at h
  have test : checkFace pts a i (cuts i) (adj i) = true := every4_at h i
  cases eq : cuts i with
  | none =>
    rw [eq] at test
    exact Or.inr ⟨adj i,mem i eq,adjacent_face test k⟩
  | some P =>
    rw [eq] at test
    exact Or.inl (boundary_face hk inside test)

#print axioms hull
#print axioms sealed
#print axioms sealed_sound

end PolyHex.TileCert
