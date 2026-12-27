import FacetMultiplicity
import QuadWedge
import Assembly

/-!
# Relative interiors of shared quadrilaterals

Restrict the mesh to just the two incident cells. Their union contains
a neighborhood of the diagonal crossing. Contracting this neighborhood
towards a common point stays in the union by convexity of each cell.
-/
namespace PolyHex.FacetGeometry
open Set Prescribed Cubical

private theorem contracted_neighborhood {A B : Set X} (ca : Convex ℝ A) (cb : Convex ℝ B)
    {z y : X} (hz : z ∈ interior (A ∪ B)) (hy : y ∈ A ∩ B) :
    openSegment ℝ z y ⊆ interior (A ∪ B) := by
  rintro _ ⟨a,b,ha,hb,sum,rfl⟩
  let f : X → X := fun v => a⁻¹ • (v - b • y)
  have cf : Continuous f := (continuous_id.sub continuous_const).const_smul _
  have sub : f ⁻¹' interior (A ∪ B) ⊆ A ∪ B := by
    intro v hv
    have eq : a • f v + b • y = v := by
      unfold f
      rw [smul_inv_smul₀ ha.ne',sub_add_cancel]
    have inside : f v ∈ A ∪ B := interior_subset hv
    rcases inside with h|h
    · exact Or.inl (eq ▸ ca h hy.1 ha.le hb.le sum)
    · exact Or.inr (eq ▸ cb h hy.2 ha.le hb.le sum)
  apply interior_maximal sub (isOpen_interior.preimage cf)
  rw [mem_preimage]
  unfold f
  rw [add_sub_cancel_right,inv_smul_smul₀ ha.ne']
  exact hz

variable {ι : Type} {H : Set X} {m : Mesh H ι} (r : Regular m) {g : Quad} {i j : ι}
include r

/-- The two named cells alone cover an ambient neighborhood of each
    point in the relative interior of their common quadrilateral. -/
theorem shared_union (a : g.body ⊆ (m.cell i).body) (b : g.body ⊆ (m.cell j).body)
    (ne : i ≠ j) :
    Assembly.relativeInterior g.body ⊆ interior ((m.cell i).body ∪ (m.cell j).body) := by
  let J := {k : ι // k = i ∨ k = j}
  let n : Mesh ((m.cell i).body ∪ (m.cell j).body) J := {
    cell := fun k => m.cell k.val
    cover := by
      intro x
      constructor
      · rintro (h|h)
        · exact ⟨⟨i,Or.inl rfl⟩,h⟩
        · exact ⟨⟨j,Or.inr rfl⟩,h⟩
      · rintro ⟨⟨k,rfl|rfl⟩,h⟩
        · exact Or.inl h
        · exact Or.inr h
    meet := fun k l => m.meet k.val l.val }
  have reg : Regular n :=
    ⟨fun k => r.full k.val,fun _ _ eq => Subtype.ext (r.distinct eq)⟩
  obtain ⟨z,h₀,h₁⟩ := g.diagonals
  have zg := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 h₀
  obtain ⟨L,nz,_,pos,neg⟩ := QuadWedge.wedge g z h₀ h₁
  have inside := shared_inside reg nz pos neg zg
    (i := ⟨i,Or.inl rfl⟩) (j := ⟨j,Or.inr rfl⟩) a b
    (fun eq => ne (congrArg Subtype.val eq))
  intro x hx
  rcases (Assembly.relative_radial hx).extend z zg with rfl|⟨y,hy,line⟩
  · exact inside
  · exact contracted_neighborhood (m.cell i).convex (m.cell j).convex inside ⟨a hy,b hy⟩ line

theorem shared_relative (a : g.body ⊆ (m.cell i).body) (b : g.body ⊆ (m.cell j).body)
    (ne : i ≠ j) : Assembly.relativeInterior g.body ⊆ interior H :=
  (shared_union r a b ne).trans (interior_mono (union_subset (m.subset i) (m.subset j)))

/-- The same relative interior misses the closed remainder in any
    ambient parent, without imposing convexity on the parent. -/
theorem shared_disjoint (a : g.body ⊆ (m.cell i).body) (b : g.body ⊆ (m.cell j).body)
    (ne : i ≠ j) (P : Set X) :
    Disjoint (Assembly.relativeInterior g.body) (closure (P \ H)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h := closure_mono (show P \ H ⊆ Hᶜ from fun _ hp => hp.2) hy
  rw [closure_compl] at h
  exact h (shared_relative r a b ne hx)

#print axioms contracted_neighborhood
#print axioms shared_union
#print axioms shared_relative
#print axioms shared_disjoint

end PolyHex.FacetGeometry
