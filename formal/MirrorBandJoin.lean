import MirrorBandIncidence
import MirrorBandSplit

/-!
# The assembled upper subdivision

The cap has a single quadrilateral. A side triangle keeps its two
singleton edges intact. On two incident triangles of the same odd
column the vertical split point is literally the same point.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed Reflection
noncomputable section

def Carrier (I : Type) : Cell → Type
  | none => Unit
  | some _ => I

namespace Model
variable (D : Model) {I : Type} (L : ∀ k, QuadNet (D.triangle k) I)

def pieces : ∀ r, QuadNet (D.patch r) (Carrier I r)
  | none => QuadNet.single D.cap
  | some k => L k

structure Compatible (v : Fin 4 → X) (m : Fin 4 → Plane) : Prop where
  left : ∀ k, (L k).Edge (D.point (source k)) (D.point (first k))
  right : ∀ k, (L k).Edge (D.point (source k)) (D.point (last k))
  high : ∀ i, (L (i,false)).Edge (D.hi (odd i)) (v (odd i))
  low : ∀ i, (L (i,false)).Edge (mid (odd i)) (v (odd i))
  start : ∀ i, (L (i,true)).Edge (mid (odd i)) (flat (m i,0))
  finish : ∀ i, (L (i,true)).Edge (mid (even i)) (flat (m i,0))
  on_side : ∀ i, v i ∈ segment ℝ (D.hi i) (mid i)
  marks : RimMarks m

variable {D L} {v : Fin 4 → X} {m : Fin 4 → Plane}

namespace Compatible
variable (h : D.Compatible L v m)
include h

theorem node {r : Cell} {p : Site} (a : p ∈ nodes r) :
    (D.pieces L r).Edge (D.point p) (D.point p) := by
  cases r with
  | none =>
    have e : p.1 = true := (by decide : ∀ p ∈ nodes none, p.1 = true) p a
    rw [point,if_pos e,← D.cap_vertex]
    exact ((QuadNet.single D.cap).edge () p.2).left
  | some k =>
    simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl
    · exact (h.left k).left
    · exact (h.left k).right
    · exact (h.right k).right

theorem listed {r : Cell} {p q : Site} (a : (p,q) ∈ sides r) :
    (D.pieces L r).Edge (D.point p) (D.point q) := by
  cases r with
  | none =>
    obtain ⟨i,rfl,rfl⟩ := (by decide : ∀ p q, (p,q) ∈ sides none →
      ∃ i, p = (true,i) ∧ q = (true,i+1)) p q a
    change (QuadNet.single D.cap).Edge (D.hi i) (D.hi (i+1))
    rw [← D.cap_vertex,← D.cap_vertex]
    exact (QuadNet.single D.cap).edge () i
  | some k =>
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.left k
    · exact h.right k

theorem whole {r : Cell} {p q : Site} (e : Whole r p q) :
    (D.pieces L r).Edge (D.point p) (D.point q) := by
  rcases e with ⟨rfl,a⟩|a|a
  · exact h.node a
  · exact h.listed a
  · exact (h.listed a).symm

theorem halves {r : Cell} {i : Fin 4} (e : vertical r = some i) :
    (D.pieces L r).Edge (D.hi i) (v i) ∧ (D.pieces L r).Edge (mid i) (v i) := by
  rcases r with _|⟨j,b⟩
  · contradiction
  cases b
  · have eq : odd j = i := Option.some.inj e
    subst i
    exact ⟨h.high j,h.low j⟩
  · contradiction

theorem agree : QuadNet.Agree (D.pieces L) := by
  intro r s ne x hx hy
  have hit : x ∈ D.patch r ∩ D.patch s := ⟨hx,hy⟩
  rcases D.seam ne with eq|⟨p,q,eq,hc⟩
  · exact (eq.subset hit).elim
  rw [eq] at hit
  rcases hc with ⟨a,b⟩|⟨ep,eq,er,es⟩
  · exact ⟨_,_,hit,h.whole a,h.whole b⟩
  have u : D.point p = D.hi p.2 := by
    have e : p.1 = true := congrArg Prod.fst ep
    rw [point,if_pos e]
  have w : D.point q = mid p.2 := by rw [eq]; rfl
  rw [u,w,QuadNet.Edge.split (h.on_side _)] at hit
  rcases hit with a|a
  · exact ⟨_,_,a,(h.halves er).1,(h.halves es).1⟩
  · exact ⟨_,_,a,(h.halves er).2.symm,(h.halves es).2.symm⟩

def upperNet : QuadNet (flat '' surface D.supports) (Σ r, Carrier I r) :=
  QuadNet.join (D.pieces L) D.patch_cover h.agree D.separation

theorem along (k : Tile) :
    h.upperNet.Edge (flat ((rimPair m k).1,0)) (flat ((rimPair m k).2,0)) := by
  rw [upperNet,QuadNet.join_edge]
  obtain ⟨i,b⟩ := k
  cases b
  · exact ⟨some (i,true),h.start i⟩
  · exact ⟨some (i,true),(h.finish i).symm⟩

def panels : Panels D.supports (Σ r, Carrier I r) Tile :=
  h.upperNet.panels (rimPair m) D.bounds (D.rim_cover h.marks) (D.rim_injective h.marks)
    (D.rim_ne h.marks) h.along

theorem cap_g : h.panels.g ⟨none,()⟩ = D.cap := rfl

theorem side_g (k : Tile) (a : I) : h.panels.g ⟨some k,a⟩ = (L k).g a := rfl

theorem upper_rat (hr : D.Rational) (hl : ∀ k, (L k).Rational) :
    ∀ i j, RationalPoint ((h.panels.g i).v j) := by
  rintro ⟨_|k,a⟩ j
  · change RationalPoint (D.cap.v j)
    rw [D.cap_vertex]
    exact hr.hi j
  · exact hl k a j

#print axioms node
#print axioms listed
#print axioms whole
#print axioms halves
#print axioms agree
#print axioms upperNet
#print axioms along
#print axioms panels
#print axioms cap_g
#print axioms side_g
#print axioms upper_rat
end Compatible
end Model
end
end PolyHex.MirrorBand
