import WeightedTriangle
import WeightedHalfSplit

/-!
# Prescribed triangles of a mixed tetrahedron

Opposite zero edges occupy positions 0,1 and 2,3. Each triangle is
written with its singleton first. A prescription records actual closed
facets of a concrete filling.
-/
namespace PolyHex.LocalSplit
open Set StellarMap
open Prescribed (HexFilling Tri)
open Cubical (X)
open WeightedTriangle (Carried)

variable {I J : Type} {K B : Set X} {L : HexFilling K I} {N : HexFilling B J}

def Prescribes (L : HexFilling K I) (v : Tet) (p : PieceR) : Prop :=
  (∀ k : Fin 2, Carried L ![v (Fin.natAdd 2 k),v 0,v 1]
    ![(endpoint p.overE k).val,p.e.a.val,p.e.b.val]) ∧
  (∀ k : Fin 2, Carried L ![v k.castSucc.castSucc,v 2,v 3]
    ![(endpoint p.overG k).val,p.g.a.val,p.g.b.val])

def Skin31 (L : HexFilling K I) (v : Tet) (a : Coeff) (p : DataR) : Prop :=
  (∀ i, Carried L ![v 3,v (major i 0).castSucc,v (major i 1).castSucc]
    ![(pick p.atB i).val,(pick p.edges i).a.val,(pick p.edges i).b.val]) ∧
  (∀ i, Carried L ![evaluate v a,v (major i 0).castSucc,v (major i 1).castSucc]
    ![(pick p.atD i).val,(pick p.edges i).a.val,(pick p.edges i).b.val])

theorem branch_tri (s x y : X) : Tri ![s,x,y] = convexHull ℝ {s,x,y} := by
  rw [Tri]
  simp [Matrix.range_cons,Matrix.range_cons_empty]
  apply congrArg (convexHull ℝ)
  ext z
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem Common.carried {v : WeightedTriangle.Triple} {w : WeightedTriangle.Weights}
    (l : Carried L v w) (r : Carried N v w) : Common L N (Tri v) := by
  obtain ⟨hv,hw,h⟩ := l
  exact Common.of_cover (WeightedTriangle.net hv hw).cover h (r.face hv hw)

theorem carried_mono {v : WeightedTriangle.Triple} {w : WeightedTriangle.Weights}
    (h : Carried L v w) (inc : ∀ S, L.HasFacet S → N.HasFacet S) : Carried N v w := by
  obtain ⟨hv,hw,hit⟩ := h
  exact ⟨hv,hw,fun i => inc _ (hit i)⟩

theorem Prescribes.mono {v : Tet} {p : PieceR} (h : Prescribes L v p)
    (inc : ∀ S, L.HasFacet S → N.HasFacet S) : Prescribes N v p :=
  ⟨fun i => carried_mono (h.1 i) inc,fun i => carried_mono (h.2 i) inc⟩

theorem Skin31.mono {v : Tet} {a : Coeff} {p : DataR} (h : Skin31 L v a p)
    (inc : ∀ S, L.HasFacet S → N.HasFacet S) : Skin31 N v a p :=
  ⟨fun i => carried_mono (h.1 i) inc,fun i => carried_mono (h.2 i) inc⟩

#print axioms Prescribes
#print axioms Skin31
#print axioms branch_tri
#print axioms Common.carried
#print axioms carried_mono
#print axioms Prescribes.mono
#print axioms Skin31.mono
end PolyHex.LocalSplit
