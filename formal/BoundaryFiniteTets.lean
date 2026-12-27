import BoundaryFiniteMesh
import CommonVertices

/-!
# The comparison triangulation as a finite set of tetrahedra

Intersections are exactly the hulls of shared vertices. Every boundary
triangle is a prescribed half of a quadrilateral, and each requested half
is present. The tetrahedron count is unchanged by indexing.
-/
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical

def half (v : Tuple) (diag other : Bool) : Set X :=
  let i : Fin 4 := if diag then 1 else 0
  let j : Fin 4 := if other then i+3 else i+1
  convexHull ℝ {v i,v j,v (i+2)}

structure Triangulation (K : Set X) (B : Finset Tuple) (d : Tuple → Bool) (T : Finset Tuple) :
    Prop where
  full : ∀ t ∈ T, AffineIndependent ℝ t
  distinct : ∀ t ∈ T, ∀ u ∈ T, Tet t = Tet u → t = u
  cover : ∀ x, x ∈ K ↔ ∃ t ∈ T, x ∈ Tet t
  meet : ∀ t ∈ T, ∀ u ∈ T, Tet t ∩ Tet u = convexHull ℝ (range t ∩ range u)
  skin : ∀ S, ((∃ t ∈ T, ∃ i, opposite t i = S) ∧ S ⊆ frontier K) ↔
    ∃ v ∈ B, ∃ b, S = half v (d v) b

variable {K : Set X} {B T : Finset Tuple} {F q n : ℕ} {Q : Grid K F q}
  {d : Tuple → Bool} {diag : Fin F → Bool}

namespace Lists
variable (h : Lists Q B)
include h

theorem halves (d : Tuple → Bool) (S) :
    (∃ v ∈ B, ∃ b, S = half v (d v) b) ↔
      ∃ i b, S = halfQuad (Q.quad i) (d (Q.quad i).v) b := by
  constructor
  · rintro ⟨v,hv,b,he⟩
    obtain ⟨i,rfl⟩ := (h v).mp hv
    exact ⟨i,b,he⟩
  · rintro ⟨i,b,he⟩
    exact ⟨_,h.all i,b,he⟩

theorem compatible (c : Triangulation K B d T) :
    Nonempty (Compatible Q (fun i => d (Q.quad i).v) T.card) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let V := fun i => (e i).val
  have mem (i) : V i ∈ T := (e i).property
  have onto (v) : v ∈ T ↔ ∃ i, V i = v := by
    constructor
    · intro hv
      exact ⟨e.symm ⟨v,hv⟩,by unfold V; rw [e.apply_symm_apply]⟩
    · rintro ⟨i,rfl⟩
      exact mem i
  have rank (i) : AffineIndependent ℝ (V i) := c.full _ (mem i)
  refine ⟨⟨V,rank,?_,?_,?_,?_⟩⟩
  · intro i j eq
    exact e.injective (Subtype.ext (c.distinct _ (mem i) _ (mem j) eq))
  · intro x
    rw [c.cover]
    constructor
    · rintro ⟨v,hv,hx⟩
      obtain ⟨i,rfl⟩ := (onto v).mp hv
      exact ⟨i,hx⟩
    · rintro ⟨i,hx⟩
      exact ⟨_,mem i,hx⟩
  · intro i j
    rw [c.meet _ (mem i) _ (mem j)]
    exact PyramidFaces.subset_extreme (rank i) inter_subset_left
  · intro S
    rw [← h.halves,← c.skin]
    refine and_congr_left' ?_
    constructor
    · rintro ⟨i,hf⟩
      obtain ⟨j,he,_⟩ := (tet_facet_iff (rank i) S).mp hf
      exact ⟨_,mem i,j,he⟩
    · rintro ⟨v,hv,j,rfl⟩
      obtain ⟨i,rfl⟩ := (onto v).mp hv
      exact ⟨i,opposite_facet (rank i) j⟩

theorem triangulation (c : Compatible Q diag n) :
    ∃ d T, Triangulation K B d T ∧ T.card = n ∧ ∀ i, d (Q.quad i).v = diag i := by
  classical
  let d := Function.extend (fun i => (Q.quad i).v) diag (fun _ => false)
  have pick (i) : d (Q.quad i).v = diag i := (Lists.injective Q).extend_apply _ _ _
  have inj : Function.Injective c.vertices := fun _ _ e => c.nodup (congrArg Tet e)
  let T := Finset.univ.map (⟨c.vertices,inj⟩ : Fin n ↪ Tuple)
  have onto (v) : v ∈ T ↔ ∃ i, c.vertices i = v := by
    rw [show T = _ from rfl,Finset.mem_map]
    exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,Finset.mem_univ _,e⟩⟩
  have mem (i) := (onto _).mpr ⟨i,rfl⟩
  let C : TetCover n K := ⟨c.vertices,c.independent,c.contact,c.nodup,by
    ext x
    rw [c.cover,mem_iUnion]⟩
  refine ⟨d,T,⟨?_,?_,?_,?_,?_⟩,?_,pick⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := (onto v).mp hv
    exact c.independent i
  · intro v hv w hw eq
    obtain ⟨i,rfl⟩ := (onto v).mp hv
    obtain ⟨j,rfl⟩ := (onto w).mp hw
    exact congrArg c.vertices (c.nodup eq)
  · intro x
    rw [c.cover]
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨_,mem i,hx⟩
    · rintro ⟨v,hv,hx⟩
      obtain ⟨i,rfl⟩ := (onto v).mp hv
      exact ⟨i,hx⟩
  · intro v hv w hw
    obtain ⟨i,rfl⟩ := (onto v).mp hv
    obtain ⟨j,rfl⟩ := (onto w).mp hw
    exact C.vertices_meet i j
  · intro S
    rw [h.halves]
    simp_rw [pick]
    rw [← c.skin]
    refine and_congr_left' ?_
    constructor
    · rintro ⟨v,hv,j,rfl⟩
      obtain ⟨i,rfl⟩ := (onto v).mp hv
      exact ⟨i,opposite_facet (c.independent i) j⟩
    · rintro ⟨i,hf⟩
      obtain ⟨j,he,_⟩ := (tet_facet_iff (c.independent i) S).mp hf
      exact ⟨_,mem i,j,he⟩
  · rw [show T = _ from rfl,Finset.card_map,Finset.card_univ,Fintype.card_fin]

#print axioms halves
#print axioms compatible
#print axioms triangulation
end Lists
#print axioms half
#print axioms Triangulation
end PolyHex.Prescribed.Unnumbered
