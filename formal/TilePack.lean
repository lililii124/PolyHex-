import TileTrim
import TileWitness
import MappedRest

/-!
# An indexed cover from the retained list

The order of the retained list is used literally. In particular the
cardinality counts geometric tetrahedra because separation rules out
any repeated body, including at different indices.
-/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

variable {ts cs : List Block} {k : ℤ} {P U : Set X}

def slot (ts : List Block) (i : Fin ts.length) : Elem ts :=
  ⟨ts.get i, List.get_mem ts i.val i.isLt⟩

theorem slot_onto (ts : List Block) : Function.Surjective (slot ts) := by
  rintro ⟨a,ha⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  exact ⟨i,Subtype.ext hi⟩

theorem slot_injective (nd : ts.Nodup) : Function.Injective (slot ts) := by
  intro i j eq
  exact (List.nodup_iff_injective_get.mp nd) (congrArg Subtype.val eq)

noncomputable def Mesh.number (m : Mesh ts k) (nd : ts.Nodup)
    (eq : P = support ts k) : TetCover ts.length P where
  v i := (slot ts i).val.real k
  rank i := m.rank (slot ts i)
  meet i j := m.meet (slot ts i) (slot ts j)
  unique := m.unique.comp (slot_injective nd)
  cover := ((slot_onto ts).iUnion_comp (fun a => Tet (a.val.real k))).trans eq.symm

theorem number_facet (m : Mesh ts k) (nd : ts.Nodup) (eq : P = support ts k)
    {a : Block} (ha : a ∈ ts) (i : Fin 4) :
    ∃ j, Facet (Tet ((m.number nd eq).v j)) (opposite (a.real k) i) := by
  obtain ⟨j,hj⟩ := slot_onto ts ⟨a,ha⟩
  refine ⟨j,?_⟩
  change Facet (Tet ((slot ts j).val.real k)) _
  rw [hj]
  exact opposite_facet (m.rank ⟨a,ha⟩) i

noncomputable def retain (m : Mesh (ts ++ cs) k) (h : Pairs (ts ++ cs))
    (cover : support (ts ++ cs) k = P) (tmp : support cs k = U) :
    TetCover ts.length (closure (interior P \ U)) :=
  m.left.number h.nodup.of_append_left (crop m h cover tmp).2

#print axioms slot_onto
#print axioms slot_injective
#print axioms Mesh.number
#print axioms number_facet
#print axioms retain
end PolyHex.TileCert
