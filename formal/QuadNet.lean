import HalfFacets
import NoncollinearSites
import ExactSkin

/-!
# Quadrilateral subdivisions and their shared edges

An edge witness may also denote a single endpoint. This convention lets
one contact test handle seams, vertices and disconnected intersections.
-/
namespace PolyHex.Prescribed
open Set Cubical

structure QuadNet (S : Set X) (I : Type) where
  g : I → Quad
  cover : (⋃ i, (g i).body) = S
  distinct : Function.Injective (fun i => (g i).body)
  meet : ∀ i j, IsExtreme ℝ (g i).body ((g i).body ∩ (g j).body)

theorem Quad.not_in_segment (g : Quad) (a b : X) : ¬ g.body ⊆ segment ℝ a b := by
  intro h
  have sub : ({g.v 0,g.v 1,g.v 2} : Set X) ⊆ g.body :=
    insert_subset_iff.mpr ⟨(g.corners 0).1,insert_subset_iff.mpr
      ⟨(g.corners 1).1,singleton_subset_iff.mpr (g.corners 2).1⟩⟩
  rw [← convexHull_pair] at h
  have inc := subset_affineSpan ℝ (convexHull ℝ ({a,b} : Set X))
  rw [affineSpan_convexHull] at inc
  exact affineIndependent_iff_not_collinear_set.mp (g.three 0 1 2 (by decide)
    (by decide) (by decide)) (collinear_of_span (collinear_pair ℝ a b) (sub.trans (h.trans inc)))

namespace QuadNet
variable {S : Set X} {I : Type} {a b c : X} (D : QuadNet S I)

def Edge (a b : X) := ∃ i, IsExtreme ℝ (D.g i).body (segment ℝ a b)
def Rational := ∀ i u, RationalPoint ((D.g i).v u)

theorem subset (i) : (D.g i).body ⊆ S :=
  (subset_iUnion (fun j => (D.g j).body) i).trans D.cover.subset

theorem covers (x) : x ∈ S ↔ ∃ i, x ∈ (D.g i).body := by
  rw [← mem_iUnion,D.cover]

theorem edge (i) (u : Fin 4) : D.Edge ((D.g i).v u) ((D.g i).v (u+1)) :=
  ⟨i,(D.g i).sides u⟩

def single (g : Quad) : QuadNet g.body Unit where
  g _ := g
  cover := by ext x; simp
  distinct := fun _ _ _ => Subsingleton.elim _ _
  meet _ _ := by rw [inter_self]

variable {D}
theorem Edge.symm (h : D.Edge a b) : D.Edge b a := by
  unfold Edge at *
  rwa [segment_symm]

theorem Edge.left (h : D.Edge a b) : D.Edge a a := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rw [segment_same]
  exact hi.trans (isExtreme_singleton.mpr (segment_endpoint a b))

theorem Edge.right (h : D.Edge a b) : D.Edge b b := h.symm.left

theorem Edge.subset (h : D.Edge a b) : segment ℝ a b ⊆ S := by
  obtain ⟨i,hi⟩ := h
  exact hi.1.trans (D.subset i)

theorem Edge.witness (h : D.Edge a b) :
    ∃ i, Assembly.Face (D.g i).body (segment ℝ a b) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_,convex_segment _ _,hi⟩
  rw [← convexHull_pair]
  exact ((finite_singleton b).insert a).isCompact_convexHull.isClosed

theorem Edge.split (h : c ∈ segment ℝ a b) :
    segment ℝ a b = segment ℝ a c ∪ segment ℝ c b := by
  have line : c ∈ range (AffineMap.lineMap a b : ℝ → X) := by
    rw [segment_eq_image_lineMap] at h
    exact image_subset_range _ _ h
  refine Subset.antisymm ?_ (union_subset
    ((convex_segment a b).segment_subset (left_mem_segment ℝ a b) h)
    ((convex_segment a b).segment_subset h (right_mem_segment ℝ a b)))
  rw [← insert_endpoints_openSegment]
  refine insert_subset_iff.mpr ⟨Or.inl (left_mem_segment _ _ _), insert_subset_iff.mpr
    ⟨Or.inr (right_mem_segment _ _ _), (openSegment_subset_union a b line).trans ?_⟩⟩
  exact insert_subset_iff.mpr ⟨Or.inl (right_mem_segment _ _ _),
    union_subset_union (openSegment_subset_segment _ _ _) (openSegment_subset_segment _ _ _)⟩

end QuadNet
#print axioms Quad.not_in_segment
#print axioms QuadNet.subset
#print axioms QuadNet.covers
#print axioms QuadNet.single
#print axioms QuadNet.edge
#print axioms QuadNet.Edge.symm
#print axioms QuadNet.Edge.left
#print axioms QuadNet.Edge.right
#print axioms QuadNet.Edge.subset
#print axioms QuadNet.Edge.witness
#print axioms QuadNet.Edge.split
end PolyHex.Prescribed
