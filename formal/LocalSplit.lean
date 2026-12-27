import StellarMap
import RealWeights

/-!
# Local weighted tetrahedron splits in real coordinates

The three child indices are 01, 02, 12, in the same order as pieces31.
Child slots are the two majority vertices, B, D. The two opposite zero
edges therefore have the endpoint orders used by Weights.Piece.
-/

namespace PolyHex.LocalSplit
noncomputable section
open Set StellarMap RealWeights Weights

abbrev Tet := Fin 4 → Point
abbrev Coeff := Fin 4 → ℝ
abbrev PieceR := Piece Positive
abbrev DataR := Data31 Positive

variable {v : Tet} {a : Coeff} {i j : Fin 3}

structure FaceCenter (a : Coeff) : Prop where
  simplex : a ∈ stdSimplex ℝ (Fin 4)
  active : ∀ k, 0 < a k ↔ k ≠ 3

def hull (v : Tet) := convexHull ℝ (range v)

def oldFace (v : Tet) (j : Fin 4) := convexHull ℝ (v '' ({j}ᶜ : Set (Fin 4)))

theorem center_faces (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (j : Fin 4) :
    evaluate v a ∈ oldFace v j ↔ j = 3 := by
  rw [oldFace, ← eval_face]
  constructor
  · rintro ⟨b, hb, eq⟩
    have ba := eval_injective hv hb.1 ha.simplex eq
    subst b
    by_contra ne
    exact ((ha.active j).mpr ne).ne' (hb.2 j (fun h => h rfl))
  · rintro rfl
    refine ⟨a, ⟨ha.simplex, ?_⟩, rfl⟩
    intro k hk
    have eq : k = 3 := by simpa using hk
    exact le_antisymm (not_lt.mp (fun h => (ha.active k).mp h eq)) (ha.simplex.1 k)

/-- An ordered tuple for each child. A permutation gives its local slots in
    terms of the original slots after one vertex is replaced. -/
structure Layout (I : Type) where
  drop : I → Fin 4
  order : I → Fin 4 → Fin 4
  distinct : ∀ r s, drop r = drop s → r = s
  inject : ∀ r k l, order r k = order r l → k = l
  onto : ∀ r k, ∃ l, order r l = k

namespace Layout
variable {I : Type} (L : Layout I)

def tet (v : Tet) (a : Coeff) (r : I) : Tet := replaced v a (L.drop r) ∘ L.order r

theorem independent (hv : AffineIndependent ℝ v) (ha : a ∈ stdSimplex ℝ (Fin 4))
    (r : I) (pos : 0 < a (L.drop r)) : AffineIndependent ℝ (L.tet v a r) :=
  AffineIndependent.comp_embedding ⟨L.order r, fun _ _ => L.inject r _ _⟩
    (child_independent hv ha pos)

theorem body (v : Tet) (ha : a ∈ stdSimplex ℝ (Fin 4)) (r : I)
    (pos : 0 < a (L.drop r)) : hull (L.tet v a r) = child v a (L.drop r) := by
  have surj : Function.Surjective (L.order r) := L.onto r
  rw [hull, tet, range_comp, surj.range_eq, image_univ, child_hull v ha pos]

theorem covers (v : Tet) (ha : a ∈ stdSimplex ℝ (Fin 4))
    (active : ∀ k, 0 < a k ↔ ∃ r, L.drop r = k) :
    (⋃ r, hull (L.tet v a r)) = hull v := by
  have pos (r : I) := (active _).mpr ⟨r, rfl⟩
  change _ = convexHull ℝ (range v)
  rw [← cover_hull v ha]
  ext x
  rw [Set.mem_iUnion, Set.mem_iUnion₂]
  constructor
  · rintro ⟨r, hx⟩
    rw [L.body v ha r (pos r)] at hx
    exact ⟨_, pos r, hx⟩
  · rintro ⟨k, hk, hx⟩
    obtain ⟨r, rfl⟩ := (active k).mp hk
    exact ⟨r, (L.body v ha r (pos r)).symm ▸ hx⟩

end Layout

def three : Layout (Fin 3) where
  drop := ![2,1,0]
  order := ![![0,1,3,2], ![0,2,3,1], ![1,2,3,0]]
  distinct := by decide
  inject := by decide
  onto := by decide

def major : Fin 3 → Fin 2 → Fin 3 := ![![0,1], ![0,2], ![1,2]]

theorem drop_active (ha : FaceCenter a) (k : Fin 4) : 0 < a k ↔ ∃ r, three.drop r = k :=
  (ha.active k).trans ((by decide : ∀ k, k ≠ 3 ↔ ∃ r, three.drop r = k) k)

theorem pos (ha : FaceCenter a) (r : Fin 3) : 0 < a (three.drop r) :=
  (drop_active ha _).mpr ⟨r, rfl⟩

theorem slots (v : Tet) (a : Coeff) (r : Fin 3) :
    three.tet v a r =
      ![v (major r 0).castSucc, v (major r 1).castSucc, v 3, evaluate v a] := by
  funext k
  fin_cases r <;> fin_cases k <;> rfl

theorem center_new (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (k : Fin 4) :
    evaluate v a ≠ v k := by
  intro eq
  obtain ⟨r, hr⟩ := (by decide : ∀ k : Fin 4, ∃ r, k ≠ three.drop r) k
  have inj := (child_independent hv ha.simplex (pos ha r)).injective
  apply hr
  apply inj
  simp only [replaced, if_neg hr, if_true, eq]

/-- One label on actual points, shared by all three children. -/
def color (v : Tet) (a : Coeff) (x : Point) : Bool := by
  classical
  exact decide (x = v 3 ∨ x = evaluate v a)

theorem old_color (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (k : Fin 4) :
    color v a (v k) = decide (k = 3) := by
  classical
  simp [color, hv.injective.eq_iff, (center_new hv ha k).symm]

theorem child_color (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (r : Fin 3) :
    color v a ∘ three.tet v a r = ![false,false,true,true] := by
  classical
  rw [slots]
  funext k
  fin_cases k
  · exact (old_color hv ha (major r 0).castSucc).trans
      ((by decide : ∀ m : Fin 3, decide (m.castSucc = 3) = false) _)
  · exact (old_color hv ha (major r 1).castSucc).trans
      ((by decide : ∀ m : Fin 3, decide (m.castSucc = 3) = false) _)
  · exact old_color hv ha 3
  · change color v a (evaluate v a) = true
    simp [color]

def pick {W : Type} (t : Triangle W) : Fin 3 → W := ![t.e01, t.e02, t.e12]

def endpoint {W : Type} (p : Pair W) : Fin 2 → W := ![p.a,p.b]

def interiorWeight (p : DataR) : Fin 3 → Positive :=
  ![arithmetic.div p.edges.e02.a p.edges.e02.b,
    arithmetic.div p.edges.e12.a p.edges.e12.b, arithmetic.one]

/-- e joins slots 0,1 and g joins slots 2,3. The two overE entries
    belong to the faces with B and D respectively. -/
def allocation (p : DataR) (r : Fin 3) : PieceR :=
  ⟨pick p.edges r, ⟨p.atB.e01, p.atD.e01⟩, ⟨pick p.atB r, pick p.atD r⟩,
   ⟨interiorWeight p (major r 0), interiorWeight p (major r 1)⟩⟩

theorem allocation_order (p : DataR) :
    pieces31 arithmetic p = [allocation p 0, allocation p 1, allocation p 2] := rfl

theorem child_exchange (p : DataR) (r : Fin 3) : exchange (allocation p r) := by
  apply (RealWeights.complete31 p).2.1
  rw [allocation_order]
  fin_cases r <;> simp

theorem exchange_directions (p : DataR) :
    ratio (allocation p 0).g (allocation p 0).overE ∧
    ratio (allocation p 1).e (allocation p 1).overG ∧
    ratio (allocation p 2).e (allocation p 2).overG :=
  ⟨(ratio_iff _ _).mp (matched arithmetic (allocation p 0).g),
   (ratio_iff _ _).mp (normalized arithmetic p.edges.e02),
   (ratio_iff _ _).mp (normalized arithmetic p.edges.e12)⟩

theorem endpoint_weight (p : DataR) (r : Fin 3) (k : Fin 2) :
    endpoint (allocation p r).overG k = interiorWeight p (major r k) := by
  fin_cases k <;> rfl

theorem inherited (p : DataR) (r : Fin 3) :
    (allocation p r).e = pick p.edges r ∧
    (allocation p r).g = ⟨p.atB.e01,p.atD.e01⟩ ∧
    (allocation p r).overE = ⟨pick p.atB r, pick p.atD r⟩ := ⟨rfl,rfl,rfl⟩

/- Identify the actual triangles. The fifth name is D. -/

private def names (v : Tet) (a : Coeff) : Fin 5 → Point :=
  ![v 0, v 1, v 2, v 3, evaluate v a]

private def code (i : Fin 3) (k : Fin 4) : Fin 5 :=
  if k = three.drop i then 4 else k.castSucc

private theorem coding (v : Tet) (a : Coeff) (i : Fin 3) :
    replaced v a (three.drop i) = names v a ∘ code i := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

private theorem name_major (v : Tet) (a : Coeff) (m : Fin 3) :
    names v a m.castSucc.castSucc = v m.castSucc := by
  fin_cases m <;> rfl

private theorem shared_codes (ne : i ≠ j) {k l : Fin 2} (same : major i k = major j l) :
    code i '' ({three.drop j}ᶜ : Set (Fin 4)) =
      {3, 4, (major i k).castSucc.castSucc} := by
  ext r
  exact (by decide : ∀ i j : Fin 3, i ≠ j → ∀ k l, major i k = major j l → ∀ r,
    (∃ t, t ≠ three.drop j ∧ code i t = r) ↔
      r = 3 ∨ r = 4 ∨ r = (major i k).castSucc.castSucc) i j ne k l same r

private theorem fan_codes (i : Fin 3) :
    code i '' ({3}ᶜ : Set (Fin 4)) =
      {(major i 0).castSucc.castSucc, (major i 1).castSucc.castSucc, 4} := by
  ext r
  exact (by decide : ∀ i : Fin 3, ∀ r,
    (∃ t, t ≠ 3 ∧ code i t = r) ↔ r = (major i 0).castSucc.castSucc ∨
      r = (major i 1).castSucc.castSucc ∨ r = 4) i r

theorem shared_assignment (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (p : DataR)
    (ne : i ≠ j) {k l : Fin 2} (same : major i k = major j l) :
    hull (three.tet v a i) ∩ hull (three.tet v a j) =
      convexHull ℝ {v 3, evaluate v a, v (major i k).castSucc} ∧
    (allocation p i).g = (allocation p j).g ∧
    endpoint (allocation p i).overG k = endpoint (allocation p j).overG l := by
  refine ⟨?_, rfl, ?_⟩
  · rw [three.body v ha.simplex i (pos ha i), three.body v ha.simplex j (pos ha j),
      shared_vertices hv ha.simplex (pos ha i) (pos ha j)
        (fun eq => ne (three.distinct i j eq)),
      coding, Set.image_comp, shared_codes ne same, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton, name_major]
    rfl
  · rw [endpoint_weight, endpoint_weight, same]

theorem matching_slots : ∀ i j, i ≠ j → ∃ k l, major i k = major j l := by decide

theorem fan_triangle (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (i : Fin 3) :
    hull (three.tet v a i) ∩ oldFace v 3 =
      convexHull ℝ {v (major i 0).castSucc, v (major i 1).castSucc, evaluate v a} := by
  have inside : Stellar.support a ⊆ ({3}ᶜ : Set (Fin 4)) :=
    fun k hk => (ha.active k).mp hk
  rw [three.body v ha.simplex i (pos ha i), oldFace,
    trace_subdivided hv ha.simplex (pos ha i) inside, coding, Set.image_comp, fan_codes,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, name_major, name_major]
  rfl

theorem mixed_whole (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (i : Fin 3) :
    hull (three.tet v a i) ∩ oldFace v (three.drop i) = oldFace v (three.drop i) := by
  have miss : ¬ Stellar.support a ⊆ ({three.drop i}ᶜ : Set (Fin 4)) :=
    fun sub => sub (pos ha i) rfl
  have diff : ({three.drop i}ᶜ : Set (Fin 4)) \ {three.drop i} = {three.drop i}ᶜ := by
    ext k
    simp
  rw [three.body v ha.simplex i (pos ha i), oldFace, trace_missing hv (pos ha i) miss, diff]

theorem shared_geometry (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (ne : i ≠ j) :
    let x := hull (three.tet v a i)
    let y := hull (three.tet v a j)
    Convex ℝ (x ∩ y) ∧ IsExtreme ℝ x (x ∩ y) ∧ IsExtreme ℝ y (x ∩ y) ∧
      x ∩ y ⊂ x ∧ Module.finrank ℝ (vectorSpan ℝ (x ∩ y)) = 2 := by
  dsimp only
  rw [three.body v ha.simplex i (pos ha i), three.body v ha.simplex j (pos ha j)]
  have hne : three.drop i ≠ three.drop j := fun eq => ne (three.distinct i j eq)
  obtain ⟨cv, l, r⟩ := shared_face hv (pos ha i) (pos ha j)
  exact ⟨cv, l, r, shared_proper hv (pos ha i) hne,
    tetrahedron_shared_dimension hv ha.simplex (pos ha i) (pos ha j) hne⟩

theorem full_span {u : Tet} (hu : AffineIndependent ℝ u) : affineSpan ℝ (hull u) = ⊤ := by
  rw [hull, affineSpan_convexHull]
  apply hu.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]

theorem split31 (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (p : DataR) :
    (⋃ r, hull (three.tet v a r)) = hull v ∧
    Function.Injective (fun r => hull (three.tet v a r)) ∧
    (pieces31 arithmetic p).length = 3 ∧ Trace31 p (pieces31 arithmetic p) ∧
    ∀ r, AffineIndependent ℝ (three.tet v a r) ∧
      affineSpan ℝ (hull (three.tet v a r)) = ⊤ ∧
      color v a ∘ three.tet v a r = ![false,false,true,true] ∧ exchange (allocation p r) := by
  obtain ⟨count, _, trace⟩ := RealWeights.complete31 p
  refine ⟨three.covers v ha.simplex (drop_active ha), ?_, count, trace, ?_⟩
  · intro i j eq
    by_contra ne
    have strict := (shared_geometry hv ha ne).2.2.2.1
    dsimp only at eq
    rw [eq, Set.inter_self] at strict
    exact strict.2 (Set.Subset.refl _)
  · intro r
    have h := three.independent hv ha.simplex r (pos ha r)
    exact ⟨h, full_span h, child_color hv ha r, child_exchange p r⟩

/- Reuse the three-way split in the other two branches. The following
   checks concern coverage, labels and weights of the final indexed pieces.
   The face-to-face proof above concerns siblings in each three-way split. -/

def Valid (c : Point → Bool) (v : Tet) (p : PieceR) : Prop :=
  AffineIndependent ℝ v ∧ affineSpan ℝ (hull v) = ⊤ ∧
  c ∘ v = ![false,false,true,true] ∧ exchange p

theorem reuse31 (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (p : DataR)
    {c : Point → Bool} (old : c ∘ v = ![false,false,false,true])
    (newLabel : c (evaluate v a) = true) (r : Fin 3) :
    Valid c (three.tet v a r) (allocation p r) := by
  have h := three.independent hv ha.simplex r (pos ha r)
  refine ⟨h, full_span h, ?_, child_exchange p r⟩
  have low (m : Fin 3) : c (v m.castSucc) = false := by
    have t := congrFun old m.castSucc
    fin_cases m <;> exact t
  rw [slots]
  funext k
  fin_cases k
  · exact low _
  · exact low _
  · exact congrFun old 3
  · exact newLabel

/-- In the 4+0 branch, the first children are E A_i A_j D. -/
def four : Layout (Fin 3) where
  drop := three.drop
  order := ![![3,0,1,2], ![3,0,2,1], ![3,1,2,0]]
  distinct := three.distinct
  inject := by decide
  onto := by decide

theorem slots40 (v : Tet) (a : Coeff) (r : Fin 3) :
    four.tet v a r =
      ![v 3, v (major r 0).castSucc, v (major r 1).castSucc, evaluate v a] := by
  funext k
  fin_cases r <;> fin_cases k <;> rfl

def color40 (v : Tet) (x : Point) : Bool := by
  classical
  exact decide (x ∉ range v)

theorem old40 (v : Tet) (k : Fin 4) : color40 v (v k) = false := by
  classical
  simp [color40, Set.mem_range_self]

theorem outer40 (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (r : Fin 3) :
    color40 v ∘ four.tet v a r = ![false,false,false,true] := by
  classical
  rw [slots40]
  funext k
  fin_cases k
  · exact old40 v 3
  · exact old40 v _
  · exact old40 v _
  · change color40 v (evaluate v a) = true
    apply decide_eq_true
    rintro ⟨t, eq⟩
    exact center_new hv ha t eq.symm

private theorem dropped_out (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (r : Fin 3) :
    v (four.drop r) ∉ hull (four.tet v a r) := by
  rw [four.body v ha.simplex r (pos ha r)]
  rintro ⟨x, hx, eq⟩
  have same : x = Stellar.vertex (four.drop r) :=
    eval_injective hv hx.1 (ite_eq_mem_stdSimplex ℝ _) (eq.trans (congrFun (eval_vertex v) _).symm)
  subst x
  obtain ⟨s, ne⟩ := (by decide : ∀ r, ∃ s, four.drop r ≠ three.drop s) r
  have gap := hx.2 (three.drop s)
  simp only [Stellar.vertex, if_neg ne, if_true, one_mul, zero_mul] at gap
  exact (pos ha s).not_le gap

theorem inner40 (hv : AffineIndependent ℝ v) (ha : FaceCenter a)
    (r : Fin 3) {b : Coeff} (hb : FaceCenter b) :
    color40 v (evaluate (four.tet v a r) b) = true := by
  classical
  apply decide_eq_true
  rintro ⟨k, eq⟩
  by_cases same : k = four.drop r
  · subst k
    apply dropped_out hv ha r
    rw [eq, hull, ← eval_simplex]
    exact ⟨b, hb.simplex, rfl⟩
  · obtain ⟨m, hm⟩ := four.onto r k
    have old : four.tet v a r m = v k := by
      simp only [Layout.tet, Function.comp_apply, hm, replaced, if_neg same]
    exact center_new (four.independent hv ha.simplex r (pos ha r)) hb m (old.trans eq).symm

def leaf40 (v : Tet) (a : Coeff) (b : Fin 3 → Coeff) (r s : Fin 3) :=
  three.tet (four.tet v a r) (b r) s

theorem split40 (hv : AffineIndependent ℝ v) (ha : FaceCenter a)
    {b : Fin 3 → Coeff} (hb : ∀ r, FaceCenter (b r))
    (p : Data40 Positive) (u w z : Positive) :
    let plan := plan40 p u w z
    (⋃ r, ⋃ s, hull (leaf40 v a b r s)) = hull v ∧
    (pieces40 arithmetic plan).length = 9 ∧ Trace40 p plan ∧
    ∀ r s, Valid (color40 v) (leaf40 v a b r s) (allocation (pick plan r) s) := by
  obtain ⟨count, _, trace, _⟩ := RealWeights.complete40 p u w z
  refine ⟨?_, count, trace, ?_⟩
  · have eq (r : Fin 3) : (⋃ s, hull (leaf40 v a b r s)) = hull (four.tet v a r) :=
      three.covers _ (hb r).simplex (drop_active (hb r))
    simp_rw [eq]
    exact four.covers _ ha.simplex (drop_active ha)
  · intro r s
    exact reuse31 (four.independent hv ha.simplex r (pos ha r)) (hb r) _
      (outer40 hv ha r) (inner40 hv ha r (hb r)) s

/- The unconditional 2+2 construction. The first two children are direct.
   The last two use one common coefficient vector b on P A0 A1. -/

structure Inside (a : Coeff) : Prop where
  simplex : a ∈ stdSimplex ℝ (Fin 4)
  positive : ∀ k, 0 < a k

def two : Layout (Fin 4) where
  drop := ![1,0,3,2]
  order := ![![1,0,2,3], ![0,1,2,3], ![3,0,1,2], ![2,0,1,3]]
  distinct := by decide
  inject := by decide
  onto := by decide

theorem slots22 (v : Tet) (a : Coeff) :
    two.tet v a =
      ![![evaluate v a, v 0, v 2, v 3], ![evaluate v a, v 1, v 2, v 3],
        ![evaluate v a, v 0, v 1, v 2], ![evaluate v a, v 0, v 1, v 3]] := by
  funext i k
  fin_cases i <;> fin_cases k <;> rfl

def color22 (v : Tet) (a : Coeff) (x : Point) : Bool := by
  classical
  exact decide (x ≠ evaluate v a ∧ x ≠ v 0 ∧ x ≠ v 1)

theorem old22 (hv : AffineIndependent ℝ v) (ha : Inside a) :
    color22 v a ∘ v = ![false,false,true,true] ∧
    color22 v a (evaluate v a) = false := by
  classical
  have fresh (k : Fin 4) : v k ≠ evaluate v a := by
    intro eq
    obtain ⟨j, ne⟩ := (by decide : ∀ k : Fin 4, ∃ j : Fin 4, k ≠ j) k
    apply ne
    apply (child_independent hv ha.simplex (ha.positive j)).injective
    simp only [replaced, if_neg ne, if_true, eq]
  constructor
  · funext k
    simp only [Function.comp_apply, color22, fresh, hv.injective.eq_iff]
    fin_cases k <;> simp
    · exact ⟨fresh 2, hv.injective.ne (by decide), hv.injective.ne (by decide)⟩
    · exact ⟨fresh 3, hv.injective.ne (by decide), hv.injective.ne (by decide)⟩
  · simp [color22]

theorem first22 (hv : AffineIndependent ℝ v) (ha : Inside a) (r : Fin 4) :
    color22 v a ∘ two.tet v a r =
      ![![false,false,true,true], ![false,false,true,true],
        ![false,false,false,true], ![false,false,false,true]] r := by
  have h := (old22 hv ha).1
  have h0 : color22 v a (v 0) = false := congrFun h 0
  have h1 : color22 v a (v 1) = false := congrFun h 1
  have h2 : color22 v a (v 2) = true := congrFun h 2
  have h3 : color22 v a (v 3) = true := congrFun h 3
  rw [slots22]
  funext j
  fin_cases r <;> fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 |
    exact (old22 hv ha).2

theorem common22 (v : Tet) (a : Coeff) {b : Coeff} (hb : FaceCenter b) :
    evaluate (two.tet v a 2) b = evaluate (two.tet v a 3) b := by
  have z : b 3 = 0 :=
    le_antisymm (not_lt.mp (fun h => (hb.active 3).mp h rfl)) (hb.simplex.1 3)
  rw [evaluate_apply, evaluate_apply, Fin.sum_univ_four, Fin.sum_univ_four, z,
    zero_smul, zero_smul]
  rfl

theorem inner22 (hv : AffineIndependent ℝ v) (ha : Inside a) {b : Coeff} (hb : FaceCenter b) :
    color22 v a (evaluate (two.tet v a 2) b) = true := by
  classical
  have h := center_new (two.independent hv ha.simplex 2 (ha.positive _)) hb
  exact decide_eq_true ⟨h 0, h 1, h 2⟩

def leaf22 (v : Tet) (a b : Coeff) (r : Fin 4) (s : Fin 3) :=
  three.tet (two.tet v a r) b s

theorem cover22 (v : Tet) (ha : Inside a) {b : Coeff} (hb : FaceCenter b) :
    hull (two.tet v a 0) ∪ hull (two.tet v a 1) ∪
      (⋃ s, hull (leaf22 v a b 2 s)) ∪ (⋃ s, hull (leaf22 v a b 3 s)) = hull v := by
  have tail (r : Fin 4) : (⋃ s, hull (leaf22 v a b r s)) = hull (two.tet v a r) :=
    three.covers _ hb.simplex (drop_active hb)
  have active (k : Fin 4) : 0 < a k ↔ ∃ r, two.drop r = k :=
    ⟨fun _ => (by decide : ∀ k, ∃ r, two.drop r = k) k, fun _ => ha.positive k⟩
  rw [tail, tail, ← two.covers v ha.simplex active]
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨r,hr⟩
    fin_cases r
    · exact Or.inl (Or.inl (Or.inl hr))
    · exact Or.inl (Or.inl (Or.inr hr))
    · exact Or.inl (Or.inr hr)
    · exact Or.inr hr

theorem split22 (hv : AffineIndependent ℝ v) (ha : Inside a)
    {b : Coeff} (hb : FaceCenter b) (p : PieceR) (h₀ h₁ : Pair Positive)
    (fan : Triangle Positive) :
    let plan := plan22 arithmetic p h₀ h₁ fan
    (pieces22 arithmetic plan).length = 8 ∧ Trace22 p plan ∧
    Valid (color22 v a) (two.tet v a 0) plan.direct0 ∧
    Valid (color22 v a) (two.tet v a 1) plan.direct1 ∧
    (∀ s, Valid (color22 v a) (leaf22 v a b 2 s) (allocation plan.side0 s)) ∧
    (∀ s, Valid (color22 v a) (leaf22 v a b 3 s) (allocation plan.side1 s)) := by
  obtain ⟨count, ex, trace, _⟩ := RealWeights.complete22 p h₀ h₁ fan
  have ind (r : Fin 4) := two.independent hv ha.simplex r (ha.positive _)
  have c := first22 hv ha
  have fresh := inner22 hv ha hb
  refine ⟨count, trace, ⟨ind 0, full_span (ind 0), c 0, ex _ ?_⟩,
    ⟨ind 1, full_span (ind 1), c 1, ex _ ?_⟩, ?_, ?_⟩
  · exact List.mem_cons_self _ _
  · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
  · exact reuse31 (ind 2) hb _ (c 2) fresh
  · rw [common22 v a hb] at fresh
    exact reuse31 (ind 3) hb _ (c 3) fresh

#print axioms center_faces
#print axioms slots
#print axioms old_color
#print axioms child_color
#print axioms child_exchange
#print axioms exchange_directions
#print axioms endpoint_weight
#print axioms inherited
#print axioms shared_assignment
#print axioms matching_slots
#print axioms fan_triangle
#print axioms mixed_whole
#print axioms shared_geometry
#print axioms split31
#print axioms slots40
#print axioms split40
#print axioms slots22
#print axioms old22
#print axioms common22
#print axioms cover22
#print axioms split22

end
end PolyHex.LocalSplit
