import Cubical
import Dyadic

/-!
Open sets attached to the actual corner coordinates. A selected corner
must belong to *every* cell through a point. Removing all other vertices
from its open star forces the selection to fix vertices. Compactness
gives a single admissible radius, independent of the later test triangles.
-/

open Set
namespace PolyHex.Cubical.Mesh
open PolyHex.Parity
local infixl:65 " ⊕₂ " => addBit
noncomputable section

variable {ι : Type} {K : Set X} (m : Mesh K ι)

def vertices := ⋃ i, range (m.cell i).corner

theorem common_corner {x : X} (hx : x ∈ K) :
    ∃ v : X, ∀ i, x ∈ (m.cell i).body → v ∈ range (m.cell i).corner := by
  obtain ⟨i,hi⟩ := (m.cover x).mp hx
  let F : Set X := {y | ∀ j, x ∈ (m.cell j).body → y ∈ (m.cell j).body}
  have he : IsExtreme ℝ (m.cell i).body F := by
    refine ⟨fun _ hy => hy i hi, ?_⟩
    intro a ha b hb z hz seg
    have aux (j : ι) (hj : x ∈ (m.cell j).body) :=
      (m.meet i j).2 ha hb ⟨hz i hi,hz j hj⟩ seg
    exact ⟨fun j hj => (aux j hj).1.2,fun j hj => (aux j hj).2.2⟩
  obtain ⟨u,hu⟩ := (m.cell i).corner_in he ⟨x,fun _ hj => hj⟩
  exact ⟨_,fun j hj => m.vertex_transfer (i:=i) (mem_range_self u) (hu j hj)⟩

/-- An ambient open set even at a concave boundary point. -/
def star (v : X) : Set X :=
  (m.vertices \ {v})ᶜ ∩ (⋃ i : {j // v ∉ range (m.cell j).corner}, (m.cell i.1).body)ᶜ

theorem mem_star {x v : X} :
    x ∈ m.star v ↔ (x ∈ m.vertices → x = v) ∧
      ∀ i, x ∈ (m.cell i).body → v ∈ range (m.cell i).corner := by
  classical
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨fun h => by_contra (fun ne => hx ⟨h,ne⟩), ?_⟩
    intro i hi
    by_contra hn
    exact hy (mem_iUnion.mpr ⟨⟨i,hn⟩,hi⟩)
  · rintro ⟨h,k⟩
    refine ⟨fun hn => hn.2 (h hn.1),?_⟩
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact i.2 (k i.1 hi)

theorem stars_cover : K ⊆ ⋃ v, m.star v := by
  intro x hx
  apply mem_iUnion.mpr
  by_cases h : x ∈ m.vertices
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨x, m.mem_star.mpr ⟨fun _ => rfl, fun _ hj => m.vertex_transfer hi hj⟩⟩
  · obtain ⟨v,hv⟩ := m.common_corner hx
    exact ⟨v,m.mem_star.mpr ⟨fun hv => (h hv).elim,hv⟩⟩

theorem star_open [Finite ι] (v : X) : IsOpen (m.star v) := by
  have fin : m.vertices.Finite := finite_iUnion (fun _ => finite_range _)
  exact (fin.diff _).isClosed.isOpen_compl.inter
    (isClosed_iUnion_of_finite (fun _ => (m.cell _).closed)).isOpen_compl

theorem uniform_stars [Finite ι] (hc : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ pick : X → X, ∀ x ∈ K, Metric.ball x δ ⊆ m.star (pick x) := by
  classical
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hc m.star_open m.stars_cover
  have all : ∀ x, ∃ v, x ∈ K → Metric.ball x δ ⊆ m.star v := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨v,hv⟩ := h x hx
      exact ⟨v,fun _ => hv⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  exact ⟨δ,hδ,fun x => (all x).choose,fun x => (all x).choose_spec⟩

/-- Compare colors of vertices in a common cell, returning zero for
    pairs that do not lie in any common cell. -/
def shared (v w : X) (i : ι) := v ∈ range (m.cell i).corner ∧ w ∈ range (m.cell i).corner

open scoped Classical in
def diff (v w : X) : Bool :=
  if h : ∃ i, m.shared v w i then
    (m.cell h.choose).color v ⊕₂ (m.cell h.choose).color w
  else false

theorem diff_eq {v w : X} {i : ι} (hv : v ∈ range (m.cell i).corner)
    (hw : w ∈ range (m.cell i).corner) :
    m.diff v w = (m.cell i).color v ⊕₂ (m.cell i).color w := by
  have h : ∃ i, m.shared v w i := ⟨i,hv,hw⟩
  rw [diff,dif_pos h]
  obtain ⟨a,b⟩ := h.choose_spec
  rw [← (m.cell h.choose).vertices] at a b
  exact m.overlap hv hw a.1 b.1

theorem diff_symm (v w : X) : m.diff v w = m.diff w v := by
  by_cases h : ∃ i, m.shared v w i
  · obtain ⟨i,a,b⟩ := h
    rw [m.diff_eq a b,m.diff_eq b a]
    exact (by decide : ∀ a b : Bool, a ⊕₂ b = b ⊕₂ a) _ _
  · have hn : ¬ ∃ i, m.shared w v i := by
      rintro ⟨i,a,b⟩
      exact h ⟨i,b,a⟩
    rw [diff, dif_neg h, diff, dif_neg hn]

private theorem triangle : ∀ a b c : Bool,
    ((a ⊕₂ b) ⊕₂ (b ⊕₂ c)) ⊕₂ (c ⊕₂ a) = false := by decide

theorem short_closed {δ : ℝ} (hδ : 0 < δ) {pick : X → X}
    (h : ∀ x ∈ K, Metric.ball x δ ⊆ m.star (pick x)) :
    Dyadic.ClosedAt (fun x y => m.diff (pick x) (pick y)) K δ := by
  intro x y z hx hy hz dxy _ dzx
  obtain ⟨i,hi⟩ := (m.cover x).mp hx
  have a := (m.mem_star.mp (h x hx (Metric.mem_ball_self hδ))).2 i hi
  have b := (m.mem_star.mp (h y hy (Metric.mem_ball.mpr dxy))).2 i hi
  have c := (m.mem_star.mp (h z hz (Metric.mem_ball.mpr (dist_comm z x ▸ dzx)))).2 i hi
  dsimp only
  rw [m.diff_eq a b,m.diff_eq b c,m.diff_eq c a]
  exact triangle _ _ _


def Edge (x y : X) : Prop := ∃ i u v, Adj u v ∧
  (m.cell i).corner u = x ∧ (m.cell i).corner v = y

def ClosedOn (S : Set X) (φ : X → X → Bool) : Prop :=
  ∀ T : Set X, Convex ℝ T → T ⊆ S → ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
    (φ x y ⊕₂ φ y z) ⊕₂ φ z x = false

/-- All dyadic levels agree with the alternating cube labels at corners. -/
theorem lift_on_corners {δ : ℝ} (hδ : 0 < δ) {pick : X → X}
    (h : ∀ x ∈ K, Metric.ball x δ ⊆ m.star (pick x)) (n : ℕ)
    (i : ι) (u v : Corner) :
    Dyadic.lift (fun x y => m.diff (pick x) (pick y)) n
      ((m.cell i).corner u) ((m.cell i).corner v) = bit u ⊕₂ bit v := by
  have onCell {x : X} (hx : x ∈ (m.cell i).body) :=
    (m.mem_star.mp (h x (m.subset i hx) (Metric.mem_ball_self hδ)))
  have same (w : Corner) : (m.cell i).corner w = pick ((m.cell i).corner w) :=
    (onCell ((m.cell i).inside w)).1 (mem_iUnion.mpr ⟨i, mem_range_self w⟩)
  have eq := Dyadic.lift_telescope (f:=fun x y => m.diff (pick x) (pick y))
    (m.cell i).convex (fun x => (m.cell i).color (pick x))
    (fun _ _ hx hy => m.diff_eq ((onCell hx).2 i hx) ((onCell hy).2 i hy))
    n ((m.cell i).inside u) ((m.cell i).inside v)
  rw [eq]
  dsimp only
  rw [← same u,← same v,(m.cell i).color_at,(m.cell i).color_at]

/-- A single symmetric edge function works on every straight triangle
    in the solid, regardless of its crossings of cell interfaces. -/
theorem global_cocycle [Finite ι] (hc : IsCompact K) :
    ∃ φ : X → X → Bool, Dyadic.Symmetric φ ∧
      (∀ x y, m.Edge x y → φ x y = true) ∧ ClosedOn K φ := by
  obtain ⟨δ,hδ,pick,h⟩ := m.uniform_stars hc
  let f := fun x y => m.diff (pick x) (pick y)
  have hs : Dyadic.Symmetric f := fun x y => m.diff_symm _ _
  have hcl : Dyadic.ClosedAt f K δ := m.short_closed hδ h
  obtain ⟨r,hr⟩ := Metric.isBounded_iff.mp hc.isBounded
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/δ) (one_lt_two : (1:ℝ) < 2)
  have bound := (div_lt_iff₀ hδ).mp hn
  refine ⟨Dyadic.lift f n,Dyadic.lift_symmetric hs n,?_,?_⟩
  · rintro _ _ ⟨i,u,v,adj,rfl,rfl⟩
    exact (m.lift_on_corners hδ h n i u v).trans (bit_edge u v adj)
  · intro T hT sub x hx y hy z hz
    exact Dyadic.lift_closed hδ hs hcl n hT sub hx hy hz
      (lt_of_le_of_lt (hr (sub hx) (sub hy)) bound)
      (lt_of_le_of_lt (hr (sub hy) (sub hz)) bound)
      (lt_of_le_of_lt (hr (sub hz) (sub hx)) bound)

#print axioms common_corner
#print axioms star_open
#print axioms stars_cover
#print axioms uniform_stars
#print axioms diff_eq
#print axioms diff_symm
#print axioms short_closed
#print axioms lift_on_corners
#print axioms global_cocycle

end
end PolyHex.Cubical.Mesh
