module

public import P.M19127

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492.w455130
variable {K : Type} [Field K] {M : w322504.{0} K}

def w484530 (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem w629905 (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ w484530 δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [w484530, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem w711437 (hδ : 0 < δ) : Monotone (w484530 δ θ R) := fun a b h => by
  unfold w484530
  gcongr

theorem w035874 (a : ℝ) : |w484530 δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [w484530]
  exact_mod_cast this

theorem w226481 (hδ : 0 < δ) : w560912.w143928 (w484530 δ θ R) :=
  ⟨w711437 hδ, R, fun a => (w035874 a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem w377625 (hδ : 0 < δ) : w560912.w143928 fun a => -w484530 δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (w711437 hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (w035874 _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem w621522 {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    w560912.comp (w484530 δ θ R) (w226481 hδ) n = w381057 R ((δ⁻¹ • n).v933416 θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ w484530 δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ w484530 δ θ R b := fun b => by
    rw [w484530, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [w560912.w900059, w381057, w560912.w722726, w560912.w664324, w560912.w328518, w560912.w927538 ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, w629905 hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem w599994 (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (w560912.comp _ (w377625 (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -w484530 δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -w484530 δ θ R (-b) ↔ ¬ m ≤ w484530 δ θ R (-b) := by
      rw [w484530]
      norm_cast
      omega
    rw [lt, w629905 hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [w560912.w900059, Set.mem_ofPred_eq, cut]

end w904492.w455130
end w357961
