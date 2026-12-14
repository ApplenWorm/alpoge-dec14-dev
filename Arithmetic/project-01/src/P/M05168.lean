import Mathlib

set_option autoImplicit false
noncomputable section
namespace w872523.P.w973064
open Matrix

variable {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ]

theorem w965088 (a : Matrix κ α ℤ) : (∃ δ : ℕ, 0 < δ ∧ ∃ a' : Matrix α κ ℤ, a' * a = δ • 1) ∨ ∃ v : α → ℤ, v ≠ 0 ∧ a *ᵥ v = 0 := by
  by_cases hd : (aᵀ * a).det = 0
  · right
    obtain ⟨v, w573381, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    refine ⟨v, w573381, ?_⟩
    have h2 : (a *ᵥ v) ⬝ᵥ (a *ᵥ v) = 0 := calc
      (a *ᵥ v) ⬝ᵥ (a *ᵥ v) = (v ᵥ* aᵀ) ⬝ᵥ (a *ᵥ v) := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (aᵀ *ᵥ (a *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
      _ = v ⬝ᵥ ((aᵀ * a) *ᵥ v) := by rw [mulVec_mulVec]
      _ = 0 := by rw [h, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  · left
    have e : (((aᵀ * a).det * (aᵀ * a).det).natAbs : ℤ) = (aᵀ * a).det * (aᵀ * a).det :=
      Int.natAbs_of_nonneg (mul_self_nonneg _)
    refine ⟨((aᵀ * a).det * (aᵀ * a).det).natAbs, Int.natAbs_pos.mpr (mul_ne_zero hd hd),
      (aᵀ * a).det • (adjugate (aᵀ * a) * aᵀ), ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, smul_smul]
    calc _ = ((((aᵀ * a).det * (aᵀ * a).det).natAbs : ℤ)) • (1 : Matrix α α ℤ) := by rw [e]
      _ = _ := by simp

theorem w691378 (x y : ℤ) (h : ∀ n : ℕ+, (x : ZMod n) = y) : x = y := by
  have h1 := h ⟨(y - x).natAbs + 1, Nat.succ_pos _⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]; exact lt_add_one _)
  omega

theorem w134549 (c : ℤ) (p : ℕ) (hc : c ≠ 0) (hp : c.natAbs < p) : (c : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact hc (Int.eq_zero_of_abs_lt_dvd h (by rw [← Int.natCast_natAbs]; exact_mod_cast hp))

theorem w006273 (α : Type) [Fintype α] (n : ℕ+) :
    ENat.card (Multiplicative (α → ZMod n)) = (((n : ℕ) ^ Fintype.card α : ℕ) : ℕ∞) := by
  rw [ENat.card_congr Multiplicative.toAdd]; simp [ENat.card_eq_coe_fintype_card, ZMod.card]

end w872523.P.w973064
