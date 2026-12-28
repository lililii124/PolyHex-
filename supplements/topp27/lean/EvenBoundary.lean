import BoundaryJoint
import FaceDuality

/-! Double counting on the actual unordered geometric edges. -/
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical Topp

def Alternates (B : Finset Tuple) (c : X → F2) :=
  ∀ v ∈ B, ∀ i : Fin 4, c (v i) ≠ c (v (i+1))

theorem parity_of_alternates {B : Finset Tuple} {c : X → F2} (h : Alternates B c)
    (E : Finset (Set X)) (he : ∀ e ∈ E, Edge B e)
    (hc : Unordered.EvenDegrees E) : E.card % 2 = 0 := by
  classical
  let V := (B ×ˢ (Finset.univ : Finset (Fin 4))).image fun p => p.1 p.2
  let W := V.filter fun x => c x = 1
  have corner {v : Tuple} (hv : v ∈ B) (i : Fin 4) : v i ∈ V :=
    Finset.mem_image.mpr ⟨(v,i),Finset.mem_product.mpr ⟨hv, Finset.mem_univ i⟩,rfl⟩
  have one (e : Set X) (he' : e ∈ E) : (W.filter (· ∈ e)).card = 1 := by
    obtain ⟨v,hv,i,rfl⟩ := he e he'
    have alt : ∀ a b : F2, a ≠ b → (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1) := by decide
    have pick (x y : X) (hx : x ∈ V) (p : c x = 1) (q : c y ≠ 1) :
        (@Finset.filter X (fun a => a ∈ ({x,y} : Set X))
          (fun _ => Classical.propDecidable _) W).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨x, ?_⟩
      ext a
      simp only [W,Finset.mem_filter,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨_,ct⟩,ep⟩ => ep.resolve_right (fun eq => q (eq ▸ ct)),
        fun eq => eq.symm ▸ ⟨⟨hx,p⟩,Or.inl rfl⟩⟩
    rcases alt _ _ (h v hv i) with g | g
    · exact pick _ _ (corner hv i) g.1 g.2
    · rw [Set.pair_comm]
      exact pick _ _ (corner hv (i+1)) g.2 g.1
  have count : E.card = ∑ x ∈ W, Unordered.degree E x := by
    calc
      E.card = ∑ e ∈ E, (W.filter (· ∈ e)).card := by
        rw [Finset.sum_congr rfl one]
        simp
      _ = _ := by
        simp only [Unordered.degree, Finset.card_filter]
        rw [Finset.sum_comm]
  rw [count]
  exact Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun x _ => Nat.dvd_of_mod_eq_zero (hc x))

#print axioms parity_of_alternates
end PolyHex.Prescribed.Unnumbered
