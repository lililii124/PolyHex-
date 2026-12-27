import TileMesh
import TileInside
import TileSeal

/-!
# Local certificates for covering a convex hull

Each block supplies one convex combination per vertex and one supporting
plane or neighbor index per face. The neighbor indices refer to the full
list even while certificates are assembled for its suffixes.
-/
namespace PolyHex.TileCert
open Set Prescribed
open Turns (Point)

structure Entry where
  weights : Fin 4 → List ℕ
  cuts : Fin 4 → Option Plane
  neighbor : Fin 4 → ℕ

def okay (pts : List Point) (ts : List Block) (a : Block) (e : Entry) : Bool :=
  a.good &&
  (List.finRange 4).all (fun i => blended pts (a.get i) (e.weights i)) &&
  sealed pts a e.cuts (fun i => ts[e.neighbor i]?.getD a)

def Certified (pts : List Point) (ts xs : List Block) : Prop :=
  ∀ a ∈ xs, ∃ e, okay pts ts a e = true

variable {pts : List Point} {ts : List Block}

theorem certCons {a : Block} {xs : List Block} (e : Entry)
    (h : okay pts ts a e = true) (t : Certified pts ts xs) :
    Certified pts ts (a :: xs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | m
  · exact ⟨e,h⟩
  · exact t b m

theorem certNil : Certified pts ts [] := by
  intro a ha
  simp at ha

theorem Certified.good (h : Certified pts ts ts) : Good ts := by
  intro a ha
  obtain ⟨e,ok⟩ := h a ha
  simp only [okay,Bool.and_eq_true] at ok
  exact ok.1.1

-- The fallback is in the list and cannot pass the distinct-neighbor test.
private theorem neighbor_mem {a : Block} (ha : a ∈ ts) (j : ℕ) :
    ts[j]?.getD a ∈ ts := by
  cases eq : ts[j]? with
  | none => exact ha
  | some b => exact List.getElem?_mem eq

theorem Certified.cover {k : ℤ} (h : Certified pts ts ts) (hk : 0 < k)
    (ne : ts ≠ []) (m : Mesh ts k) : support ts k = hull pts k := by
  have inside (a : Block) (ha : a ∈ ts) : Tet (a.real k) ⊆ hull pts k := by
    obtain ⟨e,ok⟩ := h a ha
    simp only [okay,Bool.and_eq_true,List.all_eq_true] at ok
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨i,rfl⟩
    rw [a.at_get]
    exact blended_sound (ok.1.2 i (List.mem_finRange i)) k
  apply m.cover ne inside
  intro a ha
  obtain ⟨e,ok⟩ := h a ha
  simp only [okay,Bool.and_eq_true] at ok
  exact sealed_sound hk ok.2 (fun i _ => neighbor_mem ha (e.neighbor i)) (inside a ha)

#print axioms okay
#print axioms Certified
#print axioms certCons
#print axioms certNil
#print axioms Certified.good
#print axioms Certified.cover
end PolyHex.TileCert
