import WeightedTransport
import PieceSkin

/-!
# Orienting an unordered zero edge either way

The two halves exchange places. Each quadrilateral of one orientation
has the very same vertex sequence in the other orientation.
-/
namespace PolyHex.WeightedTriangle
open Set Cubical Prescribed
noncomputable section

def reverse (v : Triple) : Triple := ![v 0,v 2,v 1]
def reverseWeights (w : Weights) : Weights := ![w 0,w 2,w 1]

variable {v : Triple} {w : Weights}

theorem reverse_indep (hv : AffineIndependent ℝ v) : AffineIndependent ℝ (reverse v) := by
  have h : reverse v = v ∘ Equiv.swap (1:Fin 3) 2 := by funext t; fin_cases t <;> rfl
  rw [h]
  exact hv.comp_embedding (Equiv.swap 1 2).toEmbedding

theorem reverse_pos (hw : ∀ i, 0 < w i) (i) : 0 < reverseWeights w i := by
  fin_cases i
  · exact hw 0
  · exact hw 2
  · exact hw 1

theorem reversed_part (v : Triple) (w : Weights) (b) :
    part (reverse v) (reverseWeights w) b = part v w (!b) := by
  funext i
  fin_cases i
  · rfl
  · cases b <;> rfl
  · exact cut_symm _ _ _ _

theorem reversed_weights (w : Weights) (b) :
    weights (reverseWeights w) b = weights w (!b) := by
  funext i
  fin_cases i
  · rfl
  · cases b <;> rfl
  · exact congrArg (fun z : ℝ => z/2) (add_comm (w 2) (w 1))

theorem reversed_body (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i) (b k) :
    ((net (reverse_indep hv) (reverse_pos hw)).g ⟨b,k⟩).body =
      ((net hv hw).g ⟨!b,k⟩).body := by
  apply congrArg (fun f : Fin 4 → X => convexHull ℝ (range f))
  funext j
  change (WeightedHalf.quad (part_indep (reverse_indep hv) (reverse_pos hw) b)
      (weights_pos (reverse_pos hw) b) k).v j =
    (WeightedHalf.quad (part_indep hv hw (!b)) (weights_pos hw (!b)) k).v j
  rw [WeightedHalf.corner,WeightedHalf.corner,reversed_part,reversed_weights]

namespace Carried
variable {K : Set X} {I : Type} {L : HexFilling K I} {x y z : X} {a b c : ℝ}

theorem swap (h : Carried L ![x,y,z] ![a,b,c]) : Carried L ![x,z,y] ![a,c,b] := by
  obtain ⟨hv,hw,f⟩ := h
  refine ⟨reverse_indep hv,reverse_pos hw,?_⟩
  rintro ⟨d,k⟩
  exact Eq.mpr (congrArg L.HasFacet (reversed_body hv hw d k)) (f ⟨!d,k⟩)

theorem edge (h : Carried L v w) {x y : X}
    (e : ∀ hv hw, (net (v:=v) (w:=w) hv hw).Edge x y) :
    L.HasFace (segment ℝ x y) := by
  obtain ⟨hv,hw,f⟩ := h
  obtain ⟨i,hi⟩ := (e hv hw).witness
  exact L.face_of_face (L.face_of_facet (f i)) hi

theorem full (h : Carried L ![x,y,z] ![a,b,c]) : L.HasFace (segment ℝ x y) :=
  h.edge (fun hv hw => side hv hw false)

theorem start (h : Carried L ![x,y,z] ![a,b,c]) : L.HasFace (segment ℝ y (cut y z b c)) :=
  h.edge (fun hv hw => half_edge hv hw false)

theorem stop (h : Carried L ![x,y,z] ![a,b,c]) : L.HasFace (segment ℝ (cut y z b c) z) :=
  h.edge (fun hv hw => (half_edge hv hw true).symm)

end Carried
#print axioms reverse_indep
#print axioms reverse_pos
#print axioms reversed_part
#print axioms reversed_weights
#print axioms reversed_body
#print axioms Carried.swap
#print axioms Carried.edge
#print axioms Carried.full
#print axioms Carried.start
#print axioms Carried.stop
end
end PolyHex.WeightedTriangle
