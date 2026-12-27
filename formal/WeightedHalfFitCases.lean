import WeightedHalfFitColors

/-!
# Matching the ordered local skins to all labelled triples

The witness at a monochromatic face is the centroid of its actual
three vertices. All orderings of the triangle use the same point.
-/
namespace PolyHex.TileRule
open Set Cubical LocalSplit
open Prescribed (HexFilling)
noncomputable section

variable {K : Set X} {I : Type} {w : Weight} {L : HexFilling K I} {v : Tet} {d b : Bool}

theorem fits22 (different : d ≠ b) (skin : Prescribes L v (data22 w v)) :
    Fits w L v ![d,d,b,b] := by
  have positions : ∀ d b : Bool, d ≠ b → ∀ i j k : Fin 4,
      i ≠ j → i ≠ k → j < k → ![d,d,b,b] j = ![d,d,b,b] k →
      i=0 ∧ j=2 ∧ k=3 ∨ i=1 ∧ j=2 ∧ k=3 ∨ i=2 ∧ j=0 ∧ k=1 ∨ i=3 ∧ j=0 ∧ k=1 := by
    decide
  apply fits_ordered
  intro i j k ij ik jk same
  rcases positions d b different i j k ij ik jk same with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨fun _ => skin.2 0,fun e => absurd e different⟩
  · exact ⟨fun _ => skin.2 1,fun e => absurd e different⟩
  · exact ⟨fun _ => skin.1 0,fun e => absurd e different.symm⟩
  · exact ⟨fun _ => skin.1 1,fun e => absurd e different.symm⟩

theorem fan31 (h : Skin31 L v faceCoefficients (data31 w v)) :
    Fan w L (v 0) (v 1) (v 2) := by
  have f : FanSkin L (top v) (StellarMap.evaluate v faceCoefficients) (sides w (top v))
      (atCenter w (top v)) := h.2
  rw [center_eq] at f
  exact fan_of_skin (w:=w) (t:=top v) f

theorem fits31 (different : d ≠ b) (skin : Skin31 L v faceCoefficients (data31 w v)) :
    Fits w L v ![d,d,d,b] := by
  have positions : ∀ d b : Bool, d ≠ b → ∀ i j k : Fin 4,
      i ≠ j → i ≠ k → j < k → ![d,d,d,b] j = ![d,d,d,b] k →
      i=0 ∧ j=1 ∧ k=2 ∨ i=1 ∧ j=0 ∧ k=2 ∨ i=2 ∧ j=0 ∧ k=1 ∨
      i=3 ∧ j=0 ∧ k=1 ∨ i=3 ∧ j=0 ∧ k=2 ∨ i=3 ∧ j=1 ∧ k=2 := by
    decide
  have f := fan31 skin
  apply fits_ordered
  intro i j k ij ik jk same
  rcases positions d b different i j k ij ik jk same with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨fun ne => absurd rfl ne,fun _ => f.at_first⟩
  · exact ⟨fun ne => absurd rfl ne,fun _ => f.at_second⟩
  · exact ⟨fun ne => absurd rfl ne,fun _ => f.at_third⟩
  · exact ⟨fun _ => skin.1 0,fun e => absurd e different.symm⟩
  · exact ⟨fun _ => skin.1 1,fun e => absurd e different.symm⟩
  · exact ⟨fun _ => skin.1 2,fun e => absurd e different.symm⟩

def CenterSkin (L : HexFilling K I) (w : Weight) (v : Tet) : Prop :=
  Skin40 L v faceCoefficients (fun _ => faceCoefficients) (data40 w v)

theorem fans40_all (h : CenterSkin L w v) :
    Fan w L (v 0) (v 1) (v 2) ∧ Fan w L (v 0) (v 1) (v 3) ∧
    Fan w L (v 0) (v 2) (v 3) ∧ Fan w L (v 1) (v 2) (v 3) := by
  have first : FanSkin L (top v) (centerOf (top v)) (sides w (top v)) (atCenter w (top v)) := by
    rw [← center_eq]
    exact h.1
  have other (i : Fin 3) : Fan w L (v (major i 0).castSucc) (v (major i 1).castSucc) (v 3) := by
    have f := h.2 i
    rw [center40_eq,data40_sides,data40_fans] at f
    exact (fan_of_skin (w:=w) (t:=triple40 v i) f).rotate
  exact ⟨fan_of_skin (w:=w) (t:=top v) first,other 0,other 1,other 2⟩

theorem fits40 (d : Bool) (skin : CenterSkin L w v) : Fits w L v ![d,d,d,d] := by
  have positions : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j < k →
      i=0 ∧ j=1 ∧ k=2 ∨ i=0 ∧ j=1 ∧ k=3 ∨ i=0 ∧ j=2 ∧ k=3 ∨
      i=1 ∧ j=0 ∧ k=2 ∨ i=1 ∧ j=0 ∧ k=3 ∨ i=1 ∧ j=2 ∧ k=3 ∨
      i=2 ∧ j=0 ∧ k=1 ∨ i=2 ∧ j=0 ∧ k=3 ∨ i=2 ∧ j=1 ∧ k=3 ∨
      i=3 ∧ j=0 ∧ k=1 ∨ i=3 ∧ j=0 ∧ k=2 ∨ i=3 ∧ j=1 ∧ k=2 := by decide
  obtain ⟨a,b,c,e⟩ := fans40_all skin
  have same (i : Fin 4) : ![d,d,d,d] i = d := by fin_cases i <;> rfl
  apply fits_ordered
  intro i j k ij ik jk _
  refine ⟨fun ne => absurd ((same i).trans (same j).symm) ne,fun _ => ?_⟩
  rcases positions i j k ij ik jk with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact a.at_first
  · exact b.at_first
  · exact c.at_first
  · exact a.at_second
  · exact b.at_second
  · exact e.at_first
  · exact a.at_third
  · exact c.at_second
  · exact e.at_second
  · exact b.at_third
  · exact c.at_third
  · exact e.at_third

#print axioms fits22
#print axioms fan31
#print axioms fits31
#print axioms fans40_all
#print axioms fits40
end
end PolyHex.TileRule
