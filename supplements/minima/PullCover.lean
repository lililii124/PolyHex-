import BoundaryJoint
import FlagCover
import HexFrontier

/-!
# Coning a convex combinatorial cube from a corner

An interior ray ends in a facet missing the apex. The three closed cones
therefore contain the closure of the interior, including all rays lying
in incident facets. No assumption of strict visibility at the apex is made.
-/

namespace PolyHex.Prescribed.Pulling
open Set Cubical HexSupport

private theorem cones_cover (a : SolidHex) {z : X}
    (f : Fin 3 → Quad)
    (bases : ∀ g, z ∉ (a.face g).body → ∃ i, (f i).body = (a.face g).body) :
    ∀ x ∈ a.cell.body, ∃ i, x ∈ Cone.cone z (f i).body := by
  let U := ⋃ i, Cone.cone z (f i).body
  have cl : IsClosed U := isClosed_iUnion_of_finite (fun i =>
    (Cone.cone_compact z (finite_range (f i).v).isCompact_convexHull).isClosed)
  have cp : IsCompact a.cell.body := by
    rw [a.cell.hull]
    exact (finite_range _).isCompact_convexHull
  have inside : interior a.cell.body ⊆ U := by
    intro x hx
    by_cases eq : x = z
    · subst x
      exact mem_iUnion.mpr ⟨0, Cone.apex _ _⟩
    obtain ⟨y,hy,seg,last⟩ := FlagCover.last_point cp (interior_subset hx) eq
    have front : y ∈ frontier a.cell.body := by
      refine ⟨subset_closure hy, ?_⟩
      intro hi
      obtain ⟨t,ht,step⟩ := PlaneCut.small_step isOpen_interior hi (y-z)
      exact last t ht (interior_subset step)
    obtain ⟨g,hg⟩ := a.frontier_cover front
    have miss : z ∉ (a.face g).body := fun hz =>
      (a.face_frontier g ((a.face g).convex.segment_subset hz hg seg)).2 hx
    obtain ⟨i,he⟩ := bases g miss
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [he]
    exact mem_insert_iff.mpr (.inr (mem_iUnion₂.mpr ⟨y,hg,seg⟩))
  intro x hx
  have full := Residue.regular_convex a.cell.closed a.cell.convex a.full
  exact mem_iUnion.mp (closure_minimal inside cl (full.symm.subset hx))

private def farSide (u : Corner) (i : Fin 3) : Fin 6 := wall (flip u i) i

private theorem far_misses : ∀ u i, ¬ On (farSide u i) u := by decide

private theorem far_lists : ∀ u g, ¬ On g u → ∃ i, farSide u i = g := by decide

theorem three_bases (c : HexCell) {z : X} (hz : z ∈ c.body.extremePoints ℝ) :
    ∃ f : Fin 3 → Quad, (∀ i, Facet c.body (f i).body) ∧
      (∀ i, z ∉ (f i).body) ∧ ∀ x ∈ c.body, ∃ i, x ∈ Cone.cone z (f i).body := by
  rw [c.vertices] at hz
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨P⟩ := c.exists_planes
  let f := fun i => P.certified.face (farSide u i)
  rw [c.hull]
  refine ⟨f,fun i => P.certified.facet _,fun i e => far_misses u i
    ((P.side_iff (farSide u i) u).mp e), ?_⟩
  apply cones_cover P.certified f
  intro g hg
  obtain ⟨i,rfl⟩ := far_lists u g (fun h => hg ((P.side_iff g u).mpr h))
  exact ⟨i,rfl⟩

#print axioms three_bases
end PolyHex.Prescribed.Pulling
