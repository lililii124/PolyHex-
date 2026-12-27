import ApertureCover
import PyramidFaces

/-!
# Exact contacts in the reference opening

A pair of different tiles is separated in the barycentric chart
(36 b,36 c) by an integer line. Equality on the first side occurs
only at common vertices. The real linear separator then proves
extremality of the whole intersection, including empty contacts.
-/
namespace PolyHex.Aperture
open Set Projection StellarMap
noncomputable section

abbrev Node := Fin 3 ⊕ Fin 4
abbrev Tile := Option (Fin 7)

def tile (t : Fin 3 → X) : Tile → Set X
  | none => cap t
  | some k => ring t k

private def key : Tile → Fin 8
  | none => 7
  | some k => k.castSucc

private def node : Tile → Fin 4 → Node
  | none => Sum.inr
  | some k => table k ∘ ![0,1,2,0]

private def coord : Node → ℤ × ℤ :=
  Sum.elim ![(0,0),(36,0),(0,36)] ![(10,10),(15,9),(14,14),(9,15)]

private abbrev Line := ℤ × ℤ × ℤ

private def lines : Fin 8 → Fin 8 → Line :=
  ![
  ![(0,0,0),(1,2,36),(-1,1,0),(-3,5,0),(-2,3,0),(3,7,108),(-2,3,7),(-1,2,3)],
  ![(-1,-2,-36),(0,0,0),(-2,-1,-36),(-1,-1,-26),(-1,-1,-26),(-7,-11,-252),(-11,-7,-252),(-1,-1,-28)],
  ![(1,-1,0),(2,1,36),(0,0,0),(3,-2,0),(5,-3,0),(3,-2,7),(7,3,108),(2,-1,3)],
  ![(3,-5,0),(1,1,26),(-3,2,0),(0,0,0),(-1,1,0),(1,1,24),(0,1,12),(1,5,60)],
  ![(2,-3,0),(1,1,26),(-5,3,0),(1,-1,0),(0,0,0),(1,0,12),(1,1,24),(5,1,60)],
  ![(-3,-7,-108),(7,11,252),(-3,2,-7),(-1,-1,-24),(-1,0,-12),(0,0,0),(-1,1,0),(-5,-1,-84)],
  ![(2,-3,-7),(11,7,252),(-7,-3,-108),(0,-1,-12),(-1,-1,-24),(1,-1,0),(0,0,0),(-1,-5,-84)],
  ![(1,-2,-3),(1,1,28),(-2,1,-3),(-1,-5,-60),(-5,-1,-60),(5,1,84),(1,5,84),(0,0,0)]]

private def score (l : Line) (v : Node) : ℤ :=
  l.1 * (coord v).1 + l.2.1 * (coord v).2

private def cert (i j : Tile) : Prop :=
  let l := lines (key i) (key j)
  (∀ a, score l (node i a) ≤ l.2.2 ∧
    (score l (node i a) = l.2.2 → ∃ b, node j b = node i a)) ∧
  (∀ a, l.2.2 ≤ score l (node j a)) ∧ ∃ a, score l (node i a) < l.2.2

private instance (i j : Tile) : Decidable (cert i j) := by
  unfold cert
  infer_instance

private theorem check : ∀ i j : Tile, i ≠ j → cert i j := by
  decide

private def weights : Node → X := Sum.elim Stellar.vertex coeff

private def linear (l : Line) : X →ₗ[ℝ] ℝ :=
  (36 * (l.1 : ℝ)) • LinearMap.proj 1 + (36 * (l.2.1 : ℝ)) • LinearMap.proj 2

private theorem real_score (l : Line) (v : Node) :
    linear l (weights v) = (score l v : ℝ) := by
  rcases v with a|b
  · fin_cases a <;> norm_num [linear,weights,Stellar.vertex,score,coord,Fin.ext_iff] <;> ring
  · fin_cases b <;> norm_num [linear,weights,coeff,score,coord] <;> ring

private def patch (i : Tile) : Set X := convexHull ℝ (range (weights ∘ node i))

private theorem patch_sub (i : Tile) : patch i ⊆ stdSimplex ℝ (Fin 3) := by
  apply convexHull_min _ (convex_stdSimplex ℝ _)
  rintro _ ⟨a,rfl⟩
  rw [Function.comp_apply]
  cases node i a with
  | inl j => exact ite_eq_mem_stdSimplex ℝ j
  | inr j => exact ⟨fun k => (coeff_pos j k).le,coeff_sum j⟩

private theorem image_patch (t : Fin 3 → X) (i : Tile) :
    evaluate t '' patch i = tile t i := by
  have eq : evaluate t ∘ weights = Sum.elim t (corner t) := by
    funext v
    rcases v with a|b
    · exact congrFun (eval_vertex t) a
    · rfl
  rw [patch,LinearMap.image_convexHull,← range_comp,← Function.comp_assoc,eq]
  cases i with
  | none => rfl
  | some k =>
    have onto : Function.Surjective (![0,1,2,0] : Fin 4 → Fin 3) := by
      intro j
      exact ⟨j.castSucc,by fin_cases j <;> rfl⟩
    change convexHull ℝ (range (ringPoints t k ∘ (![0,1,2,0] : Fin 4 → Fin 3))) = _
    rw [range_comp,onto.range_eq,image_univ]
    rfl

private theorem separator (i j : Tile) (ne : i ≠ j) :
    IsExtreme ℝ (patch i) (patch i ∩ patch j) ∧ ¬ patch i ⊆ patch j := by
  let l := lines (key i) (key j)
  let L := linear l
  let c : ℝ := l.2.2
  obtain ⟨low,high,a,strict⟩ := check i j ne
  have left : patch i ⊆ {x | L x ≤ c} := by
    apply convexHull_min _ (convex_halfSpace_le L.isLinear _)
    rintro _ ⟨k,rfl⟩
    change linear l (weights (node i k)) ≤ (l.2.2 : ℝ)
    rw [real_score,Int.cast_le]
    exact (low k).1
  have right : patch j ⊆ {x | c ≤ L x} := by
    apply convexHull_min _ (convex_halfSpace_ge L.isLinear _)
    rintro _ ⟨k,rfl⟩
    change (l.2.2 : ℝ) ≤ linear l (weights (node j k))
    rw [real_score,Int.cast_le]
    exact high k
  let E := patch i ∩ {x | c ≤ L x}
  have ex : IsExtreme ℝ (patch i) E := by
    refine ⟨inter_subset_left,?_⟩
    rintro x hx y hy z hz ⟨u,v,pu,pv,mass,rfl⟩
    have up : c ≤ L (u • x + v • y) := hz.2
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at up
    have lowx : L x ≤ c := left hx
    have lowy : L y ≤ c := left hy
    have one : u*c + v*c = c := by rw [← add_mul,mass,one_mul]
    refine ⟨⟨hx,show c ≤ L x from le_of_not_gt ?_⟩,hy,show c ≤ L y from le_of_not_gt ?_⟩
    · intro bad
      exact (not_lt_of_ge up) ((add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left bad pu) (mul_le_mul_of_nonneg_left lowy pv.le)).trans_eq one)
    · intro bad
      exact (not_lt_of_ge up) ((add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left lowx pu.le) (mul_lt_mul_of_pos_left bad pv)).trans_eq one)
  have eq : patch i ∩ patch j = E := by
    refine Subset.antisymm (fun x hx => ⟨hx.1,right hx.2⟩) (subset_inter ex.1 ?_)
    have cv : Convex ℝ E := (convex_convexHull ℝ _).inter (convex_halfSpace_ge L.isLinear _)
    rw [PyramidFaces.generated_by_vertices cv ex]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨⟨k,rfl⟩,hx⟩
    have e : linear l (weights (node i k)) = (l.2.2 : ℝ) := le_antisymm (left hx.1) hx.2
    rw [real_score,Int.cast_inj] at e
    obtain ⟨b,hb⟩ := (low k).2 e
    exact subset_convexHull ℝ _ ⟨b,congrArg weights hb⟩
  refine ⟨eq.symm ▸ ex,?_⟩
  intro sub
  have bad : (l.2.2 : ℝ) ≤ linear l (weights (node i a)) :=
    right (sub (subset_convexHull ℝ _ (mem_range_self a)))
  rw [real_score,Int.cast_le] at bad
  exact strict.not_le bad

theorem proper_contact {t : Fin 3 → X} (ind : AffineIndependent ℝ t)
    {i j : Tile} (ne : i ≠ j) :
    IsExtreme ℝ (tile t i) (tile t i ∩ tile t j) ∧ ¬ tile t i ⊆ tile t j := by
  rw [← image_patch,← image_patch,← (eval_injective ind).image_inter (patch_sub i) (patch_sub j)]
  obtain ⟨ex,proper⟩ := separator i j ne
  refine ⟨eval_extreme ind (patch_sub i) ex,?_⟩
  intro sub
  apply proper
  intro x hx
  obtain ⟨y,hy,e⟩ := sub (mem_image_of_mem _ hx)
  exact (eval_injective ind (patch_sub j hy) (patch_sub i hx) e) ▸ hy

theorem contact {t : Fin 3 → X} (ind : AffineIndependent ℝ t) (i j : Tile) :
    IsExtreme ℝ (tile t i) (tile t i ∩ tile t j) := by
  by_cases e : i = j
  · rw [e,inter_self]
  exact (proper_contact ind e).1

theorem tile_cover (t : Fin 3 → X) : convexHull ℝ (range t) = ⋃ i, tile t i := by
  ext x
  rw [cover_iff,mem_iUnion]
  constructor
  · rintro (h|⟨k,h⟩)
    · exact ⟨none,h⟩
    · exact ⟨some k,h⟩
  · rintro ⟨(_|k),h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,h⟩

#print axioms contact
#print axioms tile_cover
#print axioms proper_contact
#print axioms check
#print axioms image_patch
#print axioms real_score

end
end PolyHex.Aperture
