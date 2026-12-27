import PullContact
import PullCover
import PullQuad
import PullSkin

/-!
# A conforming tetrahedralization with at most six simplices per cell

The choice rule is fixed once for the entire complex. This includes
boundary faces and faces shared by cells with unrelated local labels.
No choice of diagonals is part of the hexahedral mesh input.
-/
namespace PolyHex.Prescribed.Pulling
open Set Cubical

private theorem split_base {z : X} (g : Quad) (d : Bool) {x : X}
    (hx : x ∈ Cone.cone z g.body) :
    ∃ b, x ∈ Cone.cone z (halfQuad g d b) := by
  by_cases e : x = z
  · exact ⟨false,e.symm ▸ Cone.apex _ _⟩
  obtain ⟨t,ht,h⟩ := (Cone.mem_cone e).mp hx
  rw [← halfQuad_union g d] at h
  rcases h with h|h
  · exact ⟨false,(Cone.mem_cone e).mpr ⟨t,ht,h⟩⟩
  · exact ⟨true,(Cone.mem_cone e).mpr ⟨t,ht,h⟩⟩

theorem six (o : Rule) (c : HexCell) :
    ∃ v : Fin 3 × Bool → Fin 4 → X, (∀ i, AffineIndependent ℝ (v i)) ∧
      (∀ i, Pull o c.body (range (v i))) ∧
      ∀ x ∈ c.body, ∃ i, x ∈ Tet (v i) := by
  let z := o.pick c.body
  have hz : z ∈ c.body.extremePoints ℝ := o.mem ⟨_,c.extreme (false,false,false)⟩
  obtain ⟨f,fac,miss,cover⟩ := three_bases c hz
  choose d halves using fun i => quad_pull o (f i)
  let w := fun i b => halfTriple (f i) (d i) b
  let v := fun a : Fin 3 × Bool => (Fin.cons z (w a.1 a.2) : Fin 4 → X)
  refine ⟨v,?_,?_,?_⟩
  · rintro ⟨i,b⟩
    have sub : range (w i b) ⊆ (f i).body := by
      apply (subset_convexHull ℝ _).trans
      unfold w
      rw [half_hull]
      exact halfQuad_subset _ _ _
    apply ConeSimplex.independent_cons_of_not_mem (half_independent (f i) (d i) b)
    exact fun h => miss i (Center.face_span (f i).convex (fac i).1.2.2.2 hz.1
      (affineSpan_mono ℝ sub h))
  · rintro ⟨i,b⟩
    change Pull o c.body (range (Fin.cons z (w i b) : Fin 4 → X))
    rw [Fin.range_cons]
    exact Pull.step c.convex hz (fac i).1.2.2.2 (miss i) (halves i b)
  · intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    obtain ⟨b,hb⟩ := split_base _ (d i) hi
    refine ⟨(i,b),?_⟩
    change x ∈ Tet (Fin.cons z (halfTriple (f i) (d i) b))
    rwa [Tet,Fin.range_cons,← FlagContact.cone_hull,half_hull]

variable {K : Set X} {F q H : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

private theorem six_per_body (o : Rule) (L : LatticeMesh Q H) (i : Fin H) :
    ∃ v : Fin 3 × Bool → Fin 4 → X, (∀ a, AffineIndependent ℝ (v a)) ∧
      (∀ a, Pull o (L.body i) (range (v a))) ∧
      ∀ x ∈ L.body i, ∃ a, x ∈ Tet (v a) := by
  obtain ⟨c,eq⟩ := (hexCell_iff_unitCube (L.body i)).mpr
    ⟨L.compact i,L.convex i,L.cube i⟩
  rw [← eq]
  exact six o c

theorem lattice (k : Domain K) (o : Rule) (L : LatticeMesh Q H)
    (halves : ∀ f b, Pull o (Q.quad f).body (range (halfTriple (Q.quad f) (diag f) b))) :
    ∃ m, m ≤ 6 * H ∧ Nonempty (Compatible Q diag m) := by
  choose v ind pulled cover using six_per_body o L
  let e : Fin (6 * H) ≃ Fin H × Fin 3 × Bool :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
        Fintype.card_bool,Nat.mul_comm H])).symm
  let w := fun i => v (e i).1 (e i).2
  have p (i) : Pull o (L.body (e i).1) (range (w i)) := pulled _ _
  refine of_cover (Q := Q) (diag := diag) k w (fun _ => ind _ _) ?_ ?_ ?_
  · intro x
    rw [L.cover]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨a,ha⟩ := cover i x hi
      refine ⟨e.symm (i,a),?_⟩
      simpa only [w,e.apply_symm_apply] using ha
    · rintro ⟨i,hi⟩
      exact ⟨_,(p i).inside hi⟩
  · intro i j
    exact (p i).common (p j) (L.meet _ _).1 (L.meet _ _).1
  · intro i f b
    obtain ⟨⟨j,hj⟩,_⟩ := (L.skin (Q.quad f).body).mpr ⟨f,rfl⟩
    rw [← half_hull]
    exact (p i).common (halves f b)
      (FlagContact.contact_down (L.meet _ j).1 IsExtreme.rfl hj.1.2.2.2)
      (FlagContact.contact_down (L.meet j _).1 hj.1.2.2.2 IsExtreme.rfl)

#print axioms six
#print axioms lattice
end PolyHex.Prescribed.Pulling

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical Pulling
variable {K : Set X} {B : Finset Tuple}

/-- One diagonal assignment works for every hexahedral mesh of the
prescribed surface. Each mesh gives a possibly different triangulation. -/
theorem pulling_diagonals (k : Domain K) (s : Surface K B) :
    ∃ d, ∀ C, Mesh K B C → ∃ T, Triangulation K B d T ∧ T.card ≤ 6 * C.card := by
  classical
  obtain ⟨q,Q,h⟩ := s.grid
  obtain ⟨o⟩ := exists_rule
  choose diag halves using fun f => quad_pull o (Q.quad f)
  let d := Function.extend (fun i => (Q.quad i).v) diag (fun _ => false)
  refine ⟨d,fun C mesh => ?_⟩
  obtain ⟨L,_⟩ := h.index mesh
  obtain ⟨m,le,⟨c⟩⟩ := lattice k o L halves
  obtain ⟨d',T,tri,eq,pick'⟩ := h.triangulation c
  have pick (i) : d (Q.quad i).v = diag i := (Lists.injective Q).extend_apply _ _ _
  refine ⟨T,{tri with skin := ?_},eq.le.trans le⟩
  intro S
  rw [tri.skin,h.halves,h.halves]
  simp_rw [pick',pick]

#print axioms pulling_diagonals
end PolyHex.Prescribed.Unnumbered
