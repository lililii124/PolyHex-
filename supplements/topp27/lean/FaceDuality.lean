import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Solvability from testing all finite row combinations, in characteristic two. -/
namespace PolyHex.Topp
open Finset
abbrev F2 := ZMod 2

theorem twice (a : F2) : a + a = 0 := by
  have e : (2 : F2) = 0 := by decide
  rw [← two_mul, e, zero_mul]

theorem minus (a b : F2) : a - b = a + b := by
  exact (sub_eq_iff_eq_add.mpr (by rw [add_assoc, twice, add_zero]))

theorem add_zero_iff_same (a b : F2) : a + b = 0 ↔ a = b := by
  rw [← minus, sub_eq_zero]

theorem separate {V : Type} [AddCommGroup V] [Module F2 V]
    (p : Submodule F2 V) (v : V) (out : v ∉ p) :
    ∃ f : V →ₗ[F2] F2, f v = 1 ∧ ∀ w ∈ p, f w = 0 := by
  obtain ⟨f, hf⟩ := (LinearPMap.supSpanSingleton ⟨p, 0⟩ v (1 : F2) out).toFun.exists_extend
  refine ⟨f, ?_, ?_⟩
  · have e := LinearPMap.supSpanSingleton_apply_mk ⟨p, 0⟩ v (1 : F2) out 0 p.zero_mem 1
    simpa using (LinearMap.congr_fun hf _).trans e
  · intro w hw
    have e := LinearPMap.supSpanSingleton_apply_mk ⟨p, 0⟩ v (1 : F2) out w hw 0
    simpa using (LinearMap.congr_fun hf _).trans e

theorem solve_system {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F2 V]
    (A : V →ₗ[F2] (ι → F2)) (b : ι → F2)
    (test : ∀ z : ι → F2, (∀ x, ∑ i, z i * A x i = 0) → ∑ i, z i * b i = 0) :
    ∃ x, A x = b := by
  classical
  change b ∈ LinearMap.range A
  by_contra out
  obtain ⟨f, one, van⟩ := separate _ _ out
  let z := fun i => f (Pi.single i 1)
  have dual (y : ι → F2) : ∑ i, z i * y i = f y := by
    have yy : ∑ i, y i • (Pi.single i 1 : ι → F2) = y := by
      ext j
      simp [sum_apply, Pi.single_apply, ite_mul, mul_ite]
    conv => rhs; rw [← yy, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have got := test z (fun x => (dual _).trans (van _ ⟨x,rfl⟩))
  exact one_ne_zero (one.symm.trans ((dual b).symm.trans got))

variable {I F : Type} [Fintype F]

def coboundary (a b : F → I) : (I → F2) →ₗ[F2] (F → F2) where
  toFun l e := l (b e) - l (a e)
  map_add' l r := by ext e; simp only [Pi.add_apply]; abel
  map_smul' c l := by ext e; simp [mul_sub]

open Classical in
theorem potentials (a b : F → I) (val : F → F2)
    (test : ∀ z : F → F2,
      (∀ i, ∑ e, ((if b e = i then z e else 0) + (if a e = i then z e else 0)) = 0) →
      ∑ e, z e * val e = 0) :
    ∃ l : I → F2, ∀ e, l (b e) - l (a e) = val e := by
  classical
  suffices h : ∃ l, coboundary a b l = val from
    h.imp fun _ eq e => congrFun eq e
  apply solve_system
  intro z van
  apply test z
  intro i
  have eq := van (fun j => if j = i then 1 else 0)
  simpa only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, minus,
    mul_add, mul_ite, mul_one, mul_zero] using eq

#print axioms solve_system
#print axioms potentials
end PolyHex.Topp
