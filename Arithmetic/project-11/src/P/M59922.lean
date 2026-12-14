import P.M65210

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625
open w357961 w357961.w560388.w846893 MvPolynomial

variable [v074912]

theorem w625674 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : w949130 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ v074912.sz k ∧ 2 / (v074912.sz k : ℝ) ≤ v823908.w929299 k / k ∧ v823908.w929299 k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((v823908.w892680 (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ v823908.w929299 k / k * v074912.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have w809222 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : v823908.w929299 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold v823908.w929299; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have w777271 : 24 * (k:ℝ) ^ 3 ≤ v074912.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ v074912.sz k by have := v074912.w641148 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith










end w403962.w895625
