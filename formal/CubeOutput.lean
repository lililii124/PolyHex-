import CubeDomain
import CubeQuads
import CubeFaces

/-!
An end-to-end witness for all input and output predicates of the unit cube.
The domain charts, frontier, face list and actual coordinate edges are checked.
-/
namespace PolyHex.CubeExample
open PolyHex.Cubical PolyHex.Prescribed Set
noncomputable section
set_option maxHeartbeats 800000

def slots : Fin 6 → Fin 4 → Fin 12 :=
  ![![0,1,2,3],![4,5,6,7],![8,7,9,3],![10,5,11,1],![8,4,10,0],![9,6,11,2]]

def base : Fin 12 → Fin 6 × Fin 4 :=
  ![(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(3,0),(3,2)]

def l (j : Fin 12) := cycle (base j).1 (base j).2
def r (j : Fin 12) := cycle (base j).1 ((base j).2+1)
def ends (j : Fin 12) := (corner (l j), corner (r j))

private theorem indexed : ∀ f i, let j := slots f i
    (l j = cycle f i ∧ r j = cycle f (i+1)) ∨
    (r j = cycle f i ∧ l j = cycle f (i+1)) := by decide

private theorem distinct_slots : ∀ f i j, slots f i = slots f j → i = j := by decide

private theorem two_faces : Matching.ExactlyTwoFaces slots := by
  unfold Matching.ExactlyTwoFaces
  decide

private theorem index_pair : ∀ i j,
    (l i = l j ∨ l i = r j) → (r i = l j ∨ r i = r j) → i = j := by decide

private theorem endpoint (p q t : Corner)
    (h : corner p ∈ segment ℝ (corner q) (corner t)) : p = q ∨ p = t := by
  have eq := (mem_extremePoints_iff_forall_segment.mp (corner_extreme p)).2
    _ (corner_mem q) _ (corner_mem t) h
  exact eq.imp (fun h => (corner_injective h).symm) (fun h => (corner_injective h).symm)

theorem ends_unique : Function.Injective (fun j => segment ℝ (ends j).1 (ends j).2) := by
  intro i j h
  change segment ℝ (corner (l i)) (corner (r i)) =
    segment ℝ (corner (l j)) (corner (r j)) at h
  apply index_pair
  · exact endpoint _ _ _ (h ▸ left_mem_segment ℝ (corner (l i)) (corner (r i)))
  · exact endpoint _ _ _ (h ▸ right_mem_segment ℝ (corner (l i)) (corner (r i)))

theorem quad_facet (f : Fin 6) : Facet cube (quad f).body :=
  (facet_iff _).mpr ⟨f,(quad_body f).symm⟩

theorem quad_unique : Function.Injective (fun f => (quad f).body) := by
  intro f g h
  exact side_injective ((quad_body f).symm.trans (h.trans (quad_body g)))

def grid : Grid cube 6 12 where
  quad := quad
  edges := ends
  face_edge := slots
  distinct := fun f _ _ h => distinct_slots f _ _ h
  twice := two_faces
  ends := by
    intro f i
    rw [quad_v,quad_v]
    unfold ends TriangleSystem.Joins
    rcases indexed f i with ⟨a,b⟩|⟨b,a⟩
    · exact Or.inl (Prod.ext (congrArg corner a) (congrArg corner b))
    · exact Or.inr (Prod.ext (congrArg corner a) (congrArg corner b))
  different := ends_unique
  unique := quad_unique
  meet := fun f g =>
    have e := (quad_facet f).1.2.2.2
    (e.inter (quad_facet g).1.2.2.2).mono e.1 inter_subset_left
  skin := by
    intro x
    rw [cube_frontier]
    exact exists_congr fun f => by rw [quad_body]

def incidence : Necessity.FacetIncidences 1 0 6 where
  slot := fun _ j => j
  counts := by decide

def output : Output grid where
  H := 1
  I := 0
  mesh := mesh
  full := fun _ => ⟨_,center_interior⟩
  separate := fun _ _ _ => Subsingleton.elim _ _
  inc := incidence
  face := quad
  ids := quad_unique
  slots := fun _ _ _ h => h
  listed := by
    intro _ S
    change Facet cube S ↔ ∃ i, (quad i).body = S
    rw [facet_iff]
    exact exists_congr fun f => by rw [quad_body]
  boundary := by
    intro f
    have eq : Fin.natAdd 0 f = f := by apply Fin.ext; simp
    rw [eq]
    rfl

theorem rational_corner (u : Corner) : RationalPoint (corner u) := by
  intro i
  unfold corner val
  split
  · exact ⟨1, Rat.cast_one⟩
  · exact ⟨0, Rat.cast_zero⟩

theorem rational_input : grid.Rational :=
  fun i j => rational_corner (cycle i j)

theorem full_example : Domain cube ∧ Conditions grid ∧
    ∃ m : Output grid, m.H = 1 ∧ m.Rational :=
  ⟨domain,necessity domain grid ⟨output⟩,output,rfl,fun _ u => rational_corner u⟩

#print axioms ends_unique
#print axioms quad_facet
#print axioms grid
#print axioms output
#print axioms rational_input
#print axioms full_example

end
end PolyHex.CubeExample
