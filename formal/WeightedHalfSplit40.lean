import WeightedHalfSplit31

/-!
# Four equal labels

One face center gives three children with three equal labels each.
Along their common triangles the singleton is that same center.
The surviving boundary consists of the four prescribed triangular fans.
-/
namespace PolyHex.LocalSplit
open Set StellarMap
open Prescribed (HexFilling Tri)
open Cubical (X)
open RealWeights (Positive)
open WeightedTriangle (Carried)
open Weights (Pair Triangle Data40 plan40)
noncomputable section

abbrev Data40R := Data40 Positive

def allocation40 (p : Data40R) (h : Fin 3 → Positive) :=
  pick (plan40 p (h 0) (h 1) (h 2))

def edgeE (p : Data40R) : Fin 3 → Pair Positive := ![p.ea,p.eb,p.ec]

def edges40 (p : Data40R) (i : Fin 3) : Triangle (Pair Positive) :=
  ⟨edgeE p (major i 0),edgeE p (major i 1),pick p.abc i⟩

def fans40 (p : Data40R) : Fin 3 → Triangle Positive := ![p.fanEAB,p.fanEAC,p.fanEBC]

def triple40 (v : Tet) (i : Fin 3) : Fin 3 → X :=
  ![v 3,v (major i 0).castSucc,v (major i 1).castSucc]

def FanSkin {K : Set X} {I : Type} (L : HexFilling K I) (t : Fin 3 → X) (d : X)
    (e : Triangle (Pair Positive)) (w : Triangle Positive) : Prop :=
  ∀ k, Carried L ![d,t (major k 0),t (major k 1)]
    ![(pick w k).val,(pick e k).a.val,(pick e k).b.val]

def Skin40 {K : Set X} {I : Type} (L : HexFilling K I) (v : Tet) (a : Coeff)
    (b : Fin 3 → Coeff) (p : Data40R) : Prop :=
  FanSkin L (fun i => v i.castSucc) (evaluate v a) p.abc p.fanABC ∧
  ∀ i, FanSkin L (triple40 v i) (evaluate (four.tet v a i) (b i)) (edges40 p i) (fans40 p i)

theorem FanSkin.mono {K B : Set X} {I J : Type} {L : HexFilling K I} {N : HexFilling B J}
    {t d e w} (h : FanSkin L t d e w) (inc : ∀ S, L.HasFacet S → N.HasFacet S) :
    FanSkin N t d e w := fun k => carried_mono (h k) inc

theorem Skin40.mono {K B : Set X} {I J : Type} {L : HexFilling K I} {N : HexFilling B J}
    {v a b p} (h : Skin40 L v a b p) (inc : ∀ S, L.HasFacet S → N.HasFacet S) :
    Skin40 N v a b p := ⟨h.1.mono inc,fun i => (h.2 i).mono inc⟩

theorem allocation40_eq (p : Data40R) (h : Fin 3 → Positive) (i : Fin 3) :
    allocation40 p h i = ⟨edges40 p i,⟨h (major i 0),h (major i 1),pick p.fanABC i⟩,
      fans40 p i⟩ := by
  fin_cases i <;> rfl

variable {v : Tet} {a : Coeff} {p : Data40R} {h : Fin 3 → Positive}

theorem Skin31.inner40 {K : Set X} {I : Type} {L : HexFilling K I} {i : Fin 3} {b : Coeff}
    (skin : Skin31 L (four.tet v a i) b (allocation40 p h i)) (k : Fin 2) :
    Carried L ![evaluate v a,v 3,v (major i k).castSucc]
      ![(h (major i k)).val,(edgeE p (major i k)).a.val,(edgeE p (major i k)).b.val] := by
  rw [slots40,allocation40_eq] at skin
  fin_cases k
  · exact skin.1 0
  · exact skin.1 1

theorem Skin31.outer40 {K : Set X} {I : Type} {L : HexFilling K I} {i : Fin 3} {b : Coeff}
    (skin : Skin31 L (four.tet v a i) b (allocation40 p h i)) :
    Carried L ![evaluate v a,v (major i 0).castSucc,v (major i 1).castSucc]
      ![(pick p.fanABC i).val,(pick p.abc i).a.val,(pick p.abc i).b.val] ∧
    FanSkin L (triple40 v i) (evaluate (four.tet v a i) b) (edges40 p i) (fans40 p i) := by
  rw [allocation40_eq] at skin
  constructor
  · rw [slots40] at skin
    exact skin.1 2
  · intro j
    have hit := skin.2 j
    have eq (m : Fin 3) : four.tet v a i m.castSucc = triple40 v i m := by
      rw [slots40]
      fin_cases m <;> rfl
    rw [eq,eq] at hit
    exact hit

variable {b : Fin 3 → Coeff} {J : Fin 3 → Type} (hv : AffineIndependent ℝ v) (ha : FaceCenter a)
    (L : ∀ r, HexFilling (hull (four.tet v a r)) (J r))
    (skin : ∀ r, Skin31 (L r) (four.tet v a r) (b r) (allocation40 p h r))

theorem body40 (v : Tet) (ha : FaceCenter a) (i) :
    hull (four.tet v a i) = hull (three.tet v a i) :=
  (four.body v ha.simplex i (pos ha i)).trans (three.body v ha.simplex i (pos ha i)).symm

include hv ha skin in
theorem overlap40 (i j : Fin 3) (ne : i ≠ j) :
    Common (L i) (L j) (hull (four.tet v a i) ∩ hull (four.tet v a j)) := by
  obtain ⟨k,l,same⟩ := matching_slots i j ne
  have left := (skin i).inner40 k
  have right := (skin j).inner40 l
  rw [← same] at right
  have hit := Common.carried left right
  rw [tri_rotate,pair_comm (v (major i k).castSucc) (evaluate v a)] at hit
  apply hit.mono
  rw [body40 v ha,body40 v ha,(shared_assignment hv ha (allocation40 p h i) ne same).1]

def join40 : HexFilling (hull v) (Σ r, J r) :=
  four.join hv ha.simplex (drop_active ha) L (overlap40 hv ha L skin)

theorem join40_facet {S} : (join40 hv ha L skin).HasFacet S ↔ ∃ i, (L i).HasFacet S :=
  four.join_facet hv ha.simplex (drop_active ha) L _

theorem join40_rat : (join40 hv ha L skin).Rational ↔ ∀ i, (L i).Rational :=
  four.join_rat hv ha.simplex (drop_active ha) L _

theorem join40_skin : Skin40 (join40 hv ha L skin) v a b p := by
  have inc (i) (S) (u : (L i).HasFacet S) : (join40 hv ha L skin).HasFacet S :=
    (join40_facet hv ha L skin).mpr ⟨i,u⟩
  exact ⟨fun i => carried_mono (skin i).outer40.1 (inc i),
    fun i => (skin i).outer40.2.mono (inc i)⟩

theorem join40_numbered {n : ℕ}
    (L : ∀ r, HexFilling (hull (four.tet v a r)) (Fin n))
    (skin : ∀ r, Skin31 (L r) (four.tet v a r) (b r) (allocation40 p h r))
    (hv : AffineIndependent ℝ v) (ha : FaceCenter a) :
    ∃ H : HexFilling (hull v) (Fin (3*n)), Skin40 H v a b p ∧
      (H.Rational ↔ ∀ i, (L i).Rational) ∧ (∀ S, H.HasFacet S ↔ ∃ i, (L i).HasFacet S) := by
  let e := (Finite.equivFinOfCardEq
    (join31_card (J:=fun _ => Fin n) (n:=n) (fun _ => by simp))).symm
  let M := join40 hv ha L skin
  refine ⟨M.reindex e, (join40_skin hv ha L skin).mono (fun S => (M.reindex_facet e S).mpr),
    (M.reindex_rat e).trans (join40_rat hv ha L skin),fun S => ?_⟩
  exact (M.reindex_facet e S).trans (join40_facet hv ha L skin)

#print axioms FanSkin
#print axioms Skin40
#print axioms FanSkin.mono
#print axioms Skin40.mono
#print axioms allocation40_eq
#print axioms Skin31.inner40
#print axioms Skin31.outer40
#print axioms body40
#print axioms overlap40
#print axioms join40
#print axioms join40_facet
#print axioms join40_rat
#print axioms join40_skin
#print axioms join40_numbered
end
end PolyHex.LocalSplit
