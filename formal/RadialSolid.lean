import RadialPlanes

/-!
# Ordered faces of a radial frustum

Faces four and five retain the vertex orders of the two caps. A lateral
face is the convex hull of the corresponding outer and inner edges.
-/
namespace PolyHex.Radial
open Set Cubical Prescribed HexSupport CubeExample

def lateral : Fin 4 → Fin 6 := ![2,1,3,0]

theorem lateral_on : ∀ i : Fin 4, ∀ u : Corner,
    On (lateral i) u ↔ index u = i ∨ index u = i+1 := by decide

private theorem lateral_cycle (i : Fin 4) :
    range (cycle (lateral i)) =
      {cycle 4 i,cycle 4 (i+1)} ∪ {cycle 5 i,cycle 5 (i+1)} := by
  ext u
  simp only [mem_range,mem_union,mem_insert_iff,mem_singleton_iff]
  revert i u
  decide

theorem lower_corner (x y : Fin 4 → X) (i : Fin 4) :
    stack x y (cycle 4 i) = x i := by fin_cases i <;> rfl

theorem upper_corner (x y : Fin 4 → X) (i : Fin 4) :
    stack x y (cycle 5 i) = y i := by fin_cases i <;> rfl

theorem stack_lateral (x y : Fin 4 → X) (i : Fin 4) :
    sideBody (stack x y) (lateral i) =
      convexHull ℝ (segment ℝ (x i) (x (i+1)) ∪ segment ℝ (y i) (y (i+1))) := by
  rw [sideBody,range_comp,lateral_cycle,image_union,← convexHull_pair,← convexHull_pair,
    convexHull_convexHull_union_left,convexHull_convexHull_union_right]
  simp only [image_insert_eq,image_singleton,lower_corner,upper_corner]

theorem stack_rib (x y : Fin 4 → X) (cert : Planes (stack x y)) (i : Fin 4) :
    IsExtreme ℝ (body (stack x y)) (segment ℝ (x i) (y i)) := by
  have adj := (by decide : ∀ j, Adj (cycle 4 j) (cycle 5 j)) i
  have edge := ((cert.edge_iff _ _).mp adj).2
  rw [lower_corner,upper_corner] at edge
  exact edge

noncomputable section
variable (g : Quad) (p : X) (t : Fin 4 → ℝ)
  (lo : ∀ i, 0 < t i) (hi : ∀ i, t i < 1)
  (L D : X →ₗ[ℝ] ℝ) {a b : ℝ} (outer : ∀ i, L (g.v i) = a) (hp : L p < a)
  (inner : ∀ i, D (q g p t i) = b) (hd : D p < b)

def solid : SolidHex :=
  (Classical.choice (planes g p t lo hi L D outer hp inner hd)).certified

theorem solid_body :
    (solid g p t lo hi L D outer hp inner hd).cell.body =
      convexHull ℝ (g.body ∪ convexHull ℝ (range (q g p t))) :=
  stack_body _ _

theorem solid_corner (u : Corner) :
    (solid g p t lo hi L D outer hp inner hd).cell.corner u = stack g.v (q g p t) u := rfl

theorem solid_bottom :
    ((solid g p t lo hi L D outer hp inner hd).face 4).body = g.body := stack_base _ _

theorem solid_top :
    ((solid g p t lo hi L D outer hp inner hd).face 5).body =
      convexHull ℝ (range (q g p t)) := stack_top _ _

theorem solid_bottom_order :
    ((solid g p t lo hi L D outer hp inner hd).face 4).v = g.v :=
  funext (lower_corner g.v (q g p t))

theorem solid_top_order :
    ((solid g p t lo hi L D outer hp inner hd).face 5).v = q g p t :=
  funext (upper_corner g.v (q g p t))

theorem solid_lateral (i : Fin 4) :
    ((solid g p t lo hi L D outer hp inner hd).face (lateral i)).body =
      convexHull ℝ (segment ℝ (g.v i) (g.v (i+1)) ∪
        segment ℝ (q g p t i) (q g p t (i+1))) :=
  stack_lateral _ _ _

theorem solid_rib (i : Fin 4) :
    IsExtreme ℝ (solid g p t lo hi L D outer hp inner hd).cell.body
      (segment ℝ (g.v i) (q g p t i)) :=
  stack_rib _ _ (Classical.choice (planes g p t lo hi L D outer hp inner hd)) i

#print axioms lateral_on
#print axioms lower_corner
#print axioms upper_corner
#print axioms stack_lateral
#print axioms stack_rib
#print axioms solid
#print axioms solid_body
#print axioms solid_corner
#print axioms solid_bottom
#print axioms solid_top
#print axioms solid_bottom_order
#print axioms solid_top_order
#print axioms solid_lateral
#print axioms solid_rib
end
end PolyHex.Radial
