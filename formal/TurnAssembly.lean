import TurnRegion
import TurnPlanes
import HexCertificate

/-!
# Four certified hexahedra for an actual pyramid turn

The same homogeneous equivalence transports all four solids and
their labelled facets. The four cells form a regular cubical mesh
of the region they occupy, with three exact internal interfaces.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
open Set Cubical
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {f : Fin F}
  (T : M.TurnChart A f)

def hex (b : Bool) (k : Fin 4) : SolidHex :=
  (Classical.choice (Turns.planes b k)).certified.map T.C.e (T.band_positive b k)

theorem hex_body (b : Bool) (k : Fin 4) : (T.hex b k).cell.body = T.body b k := rfl

theorem hex_corner (b : Bool) (k : Fin 4) (u : Corner) :
    (T.hex b k).cell.corner u = Projection.F T.C.e.toLinearMap
      (HexSupport.stack (Turns.layer b k.castSucc) (Turns.layer b k.succ) u) := rfl

theorem hex_face (b : Bool) (k : Fin 4) (g : Fin 6) :
    ((T.hex b k).face g).body = Projection.F T.C.e.toLinearMap ''
      HexSupport.sideBody (HexSupport.stack (Turns.layer b k.castSucc) (Turns.layer b k.succ)) g :=
  SolidHex.map_face _ _ _ _

theorem bottom (b : Bool) (k : Fin 4) :
    ((T.hex b k).face 4).body = T.slice b k.castSucc := by
  rw [T.hex_face,HexSupport.stack_base,slice,Turns.plate]

theorem top (b : Bool) (k : Fin 4) :
    ((T.hex b k).face 5).body = T.slice b k.succ := by
  rw [T.hex_face,HexSupport.stack_top,slice,Turns.plate]

theorem bottom_vertex (b : Bool) (k : Fin 4) (j : Fin 4) :
    ((T.hex b k).face 4).v j =
      Projection.F T.C.e.toLinearMap (Turns.layer b k.castSucc j) := by
  fin_cases j <;> rfl

theorem top_vertex (b : Bool) (k : Fin 4) (j : Fin 4) :
    ((T.hex b k).face 5).v j =
      Projection.F T.C.e.toLinearMap (Turns.layer b k.succ j) := by
  fin_cases j <;> rfl

theorem first_face (b : Bool) : ((T.hex b 0).face 4).body = (Q.quad f).body :=
  (T.bottom b 0).trans (T.slice_zero b)

theorem last_face (b : Bool) : ((T.hex b 3).face 5).body = T.C.cap :=
  (T.top b 3).trans (T.slice_last b)

theorem last_opening (O : M.Openings A) (b : Bool) :
    ((T.hex b 3).face 5).body = (O.outside (R.leaf f)).cap :=
  (T.last_face b).trans (T.finish_match O).1

theorem first_vertex (b : Bool) (j : Fin 4) :
    ((T.hex b 0).face 4).v j =
      Q.pyramid f (z f) (Frame.orient (s.pick f) T.orientation j.castSucc) :=
  (T.bottom_vertex b 0 j).trans (T.start_corner b j)

theorem last_vertex (b : Bool) (j : Fin 4) :
    ((T.hex b 3).face 5).v j = T.C.corner (if b then j+1 else j) :=
  (T.top_vertex b 3 j).trans (T.finish_corner b j)

theorem next_vertex (b : Bool) {i j : Fin 4} (h : i.val + 1 = j.val) (k : Fin 4) :
    ((T.hex b i).face 5).v k = ((T.hex b j).face 4).v k := by
  rw [T.top_vertex,T.bottom_vertex,show i.succ = j.castSucc from Fin.ext h]

theorem next_faces (b : Bool) {i j : Fin 4} (h : i.val + 1 = j.val) :
    T.body b i ∩ T.body b j = ((T.hex b i).face 5).body ∧
    T.body b i ∩ T.body b j = ((T.hex b j).face 4).body := by
  rw [T.next_body b h,T.top,T.bottom,show i.succ = j.castSucc from Fin.ext h]
  exact ⟨rfl,rfl⟩

theorem contact (b : Bool) {i j : Fin 4} (ne : i ≠ j) :
    Disjoint (T.body b i) (T.body b j) ∨
    (Facet (T.body b i) (T.body b i ∩ T.body b j) ∧
     Facet (T.body b j) (T.body b i ∩ T.body b j)) := by
  by_cases gap : i.val + 1 < j.val ∨ j.val + 1 < i.val
  · exact Or.inl (T.apart b gap)
  right
  have joint {a c : Fin 4} (h : a.val + 1 = c.val) :
      Facet (T.body b a) (T.body b a ∩ T.body b c) ∧
      Facet (T.body b c) (T.body b a ∩ T.body b c) := by
    obtain ⟨left,right⟩ := T.next_faces b h
    constructor
    · rw [left]
      exact (T.hex b a).facet 5
    · rw [right]
      exact (T.hex b c).facet 4
  rcases (show i.val + 1 = j.val ∨ j.val + 1 = i.val by omega) with h|h
  · exact joint h
  · rw [inter_comm]
    exact (joint h).symm

theorem meet (b : Bool) (i j : Fin 4) :
    IsExtreme ℝ (T.body b i) (T.body b i ∩ T.body b j) := by
  by_cases eq : i = j
  · rw [eq,inter_self]
  rcases T.contact b eq with dis|joint
  · rw [disjoint_iff_inter_eq_empty.mp dis]
    exact ⟨empty_subset _,fun _ _ _ _ _ h => h.elim⟩
  exact joint.1.1.2.2.2

theorem distinct (b : Bool) : Function.Injective (T.body b) := by
  intro i j eq
  by_contra ne
  rcases T.contact b ne with dis|joint
  · obtain ⟨x,hx⟩ := (T.hex b i).full
    have mem : x ∈ T.body b i := interior_subset hx
    exact disjoint_left.mp dis mem (eq.subset mem)
  · exact joint.1.1.2.1 (inter_eq_self_of_subset_left eq.subset)

def mesh (b : Bool) : Mesh (T.region b) (Fin 4) where
  cell k := (T.hex b k).cell
  cover _ := mem_iUnion
  meet := T.meet b

theorem regular (b : Bool) : FacetGeometry.Regular (T.mesh b) :=
  ⟨fun k => (T.hex b k).full,T.distinct b⟩

#print axioms hex
#print axioms hex_body
#print axioms hex_corner
#print axioms hex_face
#print axioms bottom
#print axioms top
#print axioms bottom_vertex
#print axioms top_vertex
#print axioms first_face
#print axioms last_face
#print axioms last_opening
#print axioms first_vertex
#print axioms last_vertex
#print axioms next_vertex
#print axioms next_faces
#print axioms contact
#print axioms meet
#print axioms distinct
#print axioms mesh
#print axioms regular

end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
