import TileMesh
import TileInside

/-!
# Certifying that a point misses a list of tetrahedra

Each block supplies its own separating plane. The selected point is
strictly above that plane and the whole block is on or below it.
A convex combination then certifies a gap in a proposed face.
-/
namespace PolyHex.TileCert
open Set Prescribed
open Turns (Point)

def misses (x : Point) (a : Block) (L : Plane) : Bool :=
  decide (0 < L.value x) && a.all (fun y => decide (L.value y ≤ 0))

def Away (x : Point) (ts : List Block) : Prop :=
  ∀ a ∈ ts, ∃ L, misses x a L = true

theorem awayNil {x} : Away x [] := by
  intro a ha
  simp at ha

theorem awayCons {x a ts} (L : Plane) (h : misses x a L = true) (t : Away x ts) :
    Away x (a :: ts) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | tail
  · exact ⟨L,h⟩
  · exact t b tail

theorem Away.outside {x ts k} (h : Away x ts) (hk : 0 < k) :
    x.real k ∉ support ts k := by
  intro mem
  obtain ⟨i,hit⟩ := mem_iUnion.mp mem
  obtain ⟨L,test⟩ := h i.val i.property
  simp only [misses,Bool.and_eq_true,Block.all_iff,decide_eq_true_eq] at test
  have low : Tet (i.val.real k) ⊆ {y | L.cut y ≤ L.rhs k} := by
    apply convexHull_min _ (convex_halfSpace_le L.cut.isLinear _)
    rintro _ ⟨j,rfl⟩
    rw [i.val.at_get]
    rcases (test.2 j).eq_or_lt with eq|lt
    · exact (L.zero eq).le
    · exact (L.lt hk lt).le
  exact not_le_of_gt (L.gt hk test.1) (low hit)

theorem Away.not_subset {x ts k pts} (h : Away x ts) (hk : 0 < k)
    (weights : List ℕ) (ok : blended pts x weights = true) :
    ¬ hull pts k ⊆ support ts k :=
  fun sub => h.outside hk (sub (blended_sound ok k))

#print axioms misses
#print axioms Away
#print axioms awayNil
#print axioms awayCons
#print axioms Away.outside
#print axioms Away.not_subset

end PolyHex.TileCert
