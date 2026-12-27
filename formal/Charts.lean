import Extension
import TheoremOne

/-!
# Local vertex labels in arbitrary convex subsets of the solid

The global data are an edge function and its singular extension. Labels
are local to each convex patch. In particular, a pyramid can be labelled
in one step even if no boundary triangulation has yet been selected.
-/
namespace PolyHex.Prescribed
open Set Parity
local infixl:65 " ⊕₂ " => addBit
variable {K : Set Cubical.X} {F q T : ℕ} {Q : Grid K F q}
abbrev Marking (Q : Grid K F q) := Singular.Extension K Q.edges

theorem conditions_iff_marks (d : Domain K) (Q : Grid K F q) :
    Conditions Q ↔ F % 2 = 0 ∧ Nonempty (Marking Q) :=
  (Q.translation d.compact.isClosed).trans (and_congr_right fun _ =>
    Singular.extension_iff K Q.edges)

noncomputable section
namespace Marking
open Singular

def edge (E : Marking Q) (x y : X) := E.val (line x y)
def label (E : Marking Q) (a : X) (seed : Bool) (x : X) := seed ⊕₂ edge E a x
variable (E : Marking Q)

theorem symmetric (x y : X) : edge E x y = edge E y x :=
  line_test_symmetric E.test x y

theorem triangle {S : Set X} (cv : Convex ℝ S) (inside : S ⊆ K)
    {x y z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    Around (edge E) x y z := by
  let t : Simplex K := ⟨affineTriangle x y z,(continuous_affineTriangle x y z).continuousOn,
    fun _ hp => inside (affineTriangle_mem cv hx hy hz hp.1 hp.2)⟩
  have h := E.vanishes t
  have v := affineTriangle_vertices x y z
  change ((E.val (side (affineTriangle x y z) A B) ⊕₂
    E.val (side (affineTriangle x y z) B C)) ⊕₂
    E.val (side (affineTriangle x y z) C A)) = false at h
  rw [affineTriangle_side,affineTriangle_side,affineTriangle_side,v.1,v.2.1,v.2.2] at h
  exact h

theorem on_patch {S : Set X} (cv : Convex ℝ S) (inside : S ⊆ K)
    {a} (ha : a ∈ S) (seed : Bool) :
    label E a seed a = seed ∧ Labels (edge E) S (label E a seed) := by
  constructor
  · exact (by decide : ∀ b t : Bool, (b ⊕₂ b) ⊕₂ b = false → t ⊕₂ b = t) _ seed
      (triangle E cv inside ha ha ha)
  · intro x hx y hy
    have h := triangle E cv inside ha hx hy
    unfold Around at h
    rw [symmetric E y a] at h
    exact (by decide : ∀ a b c t : Bool,
      (a ⊕₂ b) ⊕₂ c = false → b = (t ⊕₂ a) ⊕₂ (t ⊕₂ c)) _ _ _ seed h

theorem shared {S R : Set X} {l r : X → Bool}
    (hl : Labels (edge E) S l) (hr : Labels (edge E) R r)
    (meet : (S ∩ R).Nonempty) :
    ∃ flip : Bool, ∀ x ∈ S ∩ R, r x = l x ⊕₂ flip := by
  obtain ⟨a,u,v⟩ := meet
  refine ⟨l a ⊕₂ r a,?_⟩
  rintro x ⟨hx,hy⟩
  exact (by decide : ∀ a b c d : Bool,
    a ⊕₂ b = c ⊕₂ d → d = b ⊕₂ (a ⊕₂ c)) _ _ _ _
      ((hl a u x hx).symm.trans (hr a v x hy))

theorem boundary_one (f : Fin F) (i : Fin 4) :
    edge E ((Q.quad f).v i) ((Q.quad f).v (i+1)) = true := by
  have h := E.one (Q.face_edge f i)
  rcases Q.ends f i with e|e
  · rw [e] at h
    exact h
  · rw [e] at h
    rw [symmetric]
    exact h

theorem alternating {S : Set X} {l : X → Bool} (hl : Labels (edge E) S l)
    (f : Fin F) (base : (Q.quad f).body ⊆ S) (i : Fin 4) :
    l ((Q.quad f).v (i+1)) = !l ((Q.quad f).v i) := by
  have hx (j : Fin 4) := base ((Q.quad f).corners j).1
  exact (by decide : ∀ a b : Bool, a ⊕₂ b = true → b = !a) _ _
    ((hl _ (hx i) _ (hx (i+1))).symm.trans (boundary_one E f i))

theorem diagonals_zero (closed : IsClosed K) (f : Fin F) (i : Fin 4) :
    edge E ((Q.quad f).v i) ((Q.quad f).v (i+2)) = false := by
  have sub : (Q.quad f).body ⊆ K :=
    fun x hx => closed.frontier_subset ((Q.skin x).mpr ⟨f,hx⟩)
  have hx (j : Fin 4) := ((Q.quad f).corners j).1
  have h := triangle E (convex_convexHull ℝ _) sub (hx i) (hx (i+1)) (hx (i+1+1))
  unfold Around at h
  rw [boundary_one,boundary_one,symmetric E _ ((Q.quad f).v i)] at h
  rw [(by decide : ∀ i : Fin 4, i+2 = i+1+1) i]
  exact h

/-- Each tetrahedron, including all of its faces, has a label chart. -/
theorem tetrahedra {diag} (tri : Compatible Q diag T) (seeds : Fin T → Bool) :
    ∃ L : Fin T → X → Bool,
      (∀ i, L i (tri.vertices i 0) = seeds i ∧
        Labels (edge E) (Tet (tri.vertices i)) (L i)) ∧
      ∀ i j, (Tet (tri.vertices i) ∩ Tet (tri.vertices j)).Nonempty →
        ∃ b, ∀ x ∈ Tet (tri.vertices i) ∩ Tet (tri.vertices j), L j x = L i x ⊕₂ b := by
  let L := fun i => label E (tri.vertices i 0) (seeds i)
  have at_i (i) : L i (tri.vertices i 0) = seeds i ∧
      Labels (edge E) (Tet (tri.vertices i)) (L i) :=
    on_patch E (convex_convexHull ℝ _) (fun x hx => (tri.cover x).mpr ⟨i,hx⟩)
      (subset_convexHull ℝ _ (mem_range_self 0)) _
  exact ⟨L,at_i,fun i j => shared E (at_i i).2 (at_i j).2⟩

end Marking
end

#print axioms conditions_iff_marks
#print axioms Marking.symmetric
#print axioms Marking.triangle
#print axioms Marking.on_patch
#print axioms Marking.shared
#print axioms Marking.boundary_one
#print axioms Marking.alternating
#print axioms Marking.diagonals_zero
#print axioms Marking.tetrahedra

end PolyHex.Prescribed
