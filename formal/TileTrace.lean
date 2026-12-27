import TileSkinHigh

/-! The boundary specification remembers each closed triangle individually. -/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

noncomputable def traces (D : List (List Point)) (k : ℤ) : Set (Set X) :=
  (fun tri => hull tri k) '' {t | t ∈ D}

theorem mem_traces {D : List (List Point)} {k : ℤ} {s : Set X} :
    s ∈ traces D k ↔ ∃ tri ∈ D, hull tri k = s := Iff.rfl

theorem traces_append (D E : List (List Point)) (k : ℤ) :
    traces (D ++ E) k = traces D k ∪ traces E k := by
  unfold traces
  rw [show {t | t ∈ D ++ E} = {t | t ∈ D} ∪ {t | t ∈ E} from
    Set.ext (fun _ => List.mem_append),image_union]

theorem union_traces (D : List (List Point)) (k : ℤ) :
    ⋃₀ traces D k = surface D k := by
  ext x
  simp only [traces,mem_sUnion,mem_image,mem_setOf_eq,surface,mem_iUnion]
  constructor
  · rintro ⟨s,⟨tri,h,rfl⟩,hx⟩
    exact ⟨tri,h,hx⟩
  · rintro ⟨tri,h,hx⟩
    exact ⟨_,⟨tri,h,rfl⟩,hx⟩

#print axioms traces
#print axioms mem_traces
#print axioms traces_append
#print axioms union_traces
end PolyHex.TileCert
