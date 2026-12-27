import TileMiss
import TileRings

/-!
# Gaps in the marked faces and pyramid base diagonals

The witness on each marked triangular face is its centroid.
Both diagonals of a pyramid base have the same midpoint, so one
separation certificate rules out both entire diagonals.
-/
namespace PolyHex.TileCert
open Turns (Point)

namespace T0
def g1 : Point := ⟨24,24,0⟩
def g2 : Point := ⟨24,0,24⟩

theorem gap1 (h : Away g1 rest) : ¬ hull [p0,p1,p2] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1,1] rfl

theorem gap2 (h : Away g2 rest) : ¬ hull [p0,p1,p3] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1,1] rfl

#print axioms g1
#print axioms g2
#print axioms gap1
#print axioms gap2
end T0

namespace T1
def g1 : Point := ⟨12,12,0⟩
def g2 : Point := ⟨12,0,12⟩

theorem gap1 (h : Away g1 rest) : ¬ hull [p0,p1,p2] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1,1] rfl

theorem gap2 (h : Away g2 rest) : ¬ hull [p0,p1,p3] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1,1] rfl

#print axioms g1
#print axioms g2
#print axioms gap1
#print axioms gap2
end T1

namespace P0
def g1 : Point := ⟨0,-30576,15288⟩
def g2 : Point := ⟨0,0,0⟩

theorem gap1 (h : Away g1 rest) : ¬ hull [p0,p1,p4] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1,1] rfl

theorem gap2 (h : Away g2 rest) : ¬ hull [p0,p2] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1] rfl

theorem gap3 (h : Away g2 rest) : ¬ hull [p1,p3] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1] rfl

#print axioms g1
#print axioms g2
#print axioms gap1
#print axioms gap2
#print axioms gap3
end P0

namespace P1
def g1 : Point := ⟨0,-55536,27768⟩
def g2 : Point := ⟨0,0,0⟩

theorem gap1 (h : Away g1 rest) : ¬ hull [p0,p1,p4] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1,1] rfl

theorem gap2 (h : Away g2 rest) : ¬ hull [p0,p2] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1] rfl

theorem gap3 (h : Away g2 rest) : ¬ hull [p1,p3] k ⊆ support rest k :=
  h.not_subset (by decide) [1,1] rfl

#print axioms g1
#print axioms g2
#print axioms gap1
#print axioms gap2
#print axioms gap3
end P1

end PolyHex.TileCert
