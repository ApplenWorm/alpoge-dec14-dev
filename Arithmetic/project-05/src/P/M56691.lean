module

public import P.M66127
import P.M26188

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v746865
variable {A : v746865}

structure v039129 (A : v746865) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
  S : A.M.Sub ι
  word : A.v968609 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.v160903
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  w829970 : v639631 e (w550236 (w550236 (w771921 (w373349 g S)) (flat (w373349 g S))) (w904492.w264436 U)) = w550236 S T

namespace v039129
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : v039129 A ι κ₁ κ₂ μ θ)
def w464261 : ℝ := A.v918804 c.g c.S + A.v918804 (w179921 κ₁ κ₂) (w373349 c.g c.S) - w322504.w553964 c.S * c.r - w522081 c.g -
  ∑ j, Real.binEntropy (w322504.w553964 (c.U j))
theorem v189190 (q N : ℕ) {α s : ℝ} (h : A.w624801 (w427422 N c.S) (α - c.r) s) :
    A.w624801 (w427422 (N * (q + 1)) c.S) α
      ((α - c.r) * (N * w322504.w553964 c.S) + q * (s - N * ∑ j, Real.binEntropy (w322504.w553964 (c.U j))) +
        (q + 1) * N * (A.v918804 c.g c.S + A.v918804 (w179921 κ₁ κ₂) (w373349 c.g c.S) - w522081 c.g)) := by
  have hw : A.v968609 (w373349 c.g c.S) := w807091 _ c.word
  have hl := (w674267.w711757 (w373349 c.g c.S)).trans (w674267.w270266 c.inj c.S)
  have hmid := w674267.w690416 c.steps ⟨c.e, c.w829970⟩ hl N h
  rw [← w674267.w487297, ← w674267.w519076] at hmid
  have w156105 := w674267.w781360 (w674267.w459327 N hw) hmid q
  rw [w674267.w699773 N hw, ← (w674267.w062633 N _).w825228, w674267.w934685, w674267.w270266 c.inj] at w156105
  have e := ((w674267.w062633 N (w373349 c.g c.S)).symm.w427422 (q + 1)).trans (w674267.w645748 _ _ _)
  refine (w674267.w051920 c.inj c.word c.bound _ (e.w424031 w156105)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem w588455 (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem w442280 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w262360 : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ w262360]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos w262360 k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem v872073 (hc : 0 ≤ c.w464261) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) : A.w624801 (w427422 (L ^ k) c.S) α
    (α * (L ^ k * w322504.w553964 c.S) + c.w464261 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (w624801.w986273 _ α).mono (by rw [w674267.w934685]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, w588455]
    refine (c.v189190 q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (w322504.w553964 (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => w674267.w652205 _)
    unfold w464261
    push_cast
    rw [pow_succ]
    linarith

theorem w802280 : c.w464261 ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.w464261 := not_le.1 hpos
  obtain ⟨B, hB⟩ := w985816 c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.w464261))
  have w532320 : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have w421561 : 2 * B < k * c.w464261 := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.v872073 hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (w442280 w532320 (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end v039129

end v746865
end w357961
