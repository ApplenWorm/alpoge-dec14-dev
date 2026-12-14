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

structure v039129 (A : v746865) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
    [Fintype θ] where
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
  have hmid := w674267.w690416 c.steps ⟨c.e, c.w829970⟩
    (by rw [w674267.w711757, w674267.w270266 c.inj]) N h
  rw [← w674267.w487297, ← w674267.w519076] at hmid
  have hs := w674267.w781360 (w674267.w459327 N hw) hmid q
  rw [w674267.w699773 N hw, ← (w674267.w062633 N _).w825228, w674267.w934685,
    w674267.w270266 c.inj] at hs
  have hg := w674267.w051920 c.inj c.word c.bound (N * (q + 1))
    ((((w674267.w062633 N _).symm.w427422 (q + 1)).trans
      (w674267.w645748 (q + 1) N _)).w424031 hs)
  refine hg.mono (le_of_eq ?_)
  push_cast
  ring

private theorem w588455 (L : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · simp

private theorem w442280 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w262360 : 0 < L := by rw [hL]; linarith
  have hp : 0 < L ^ k := pow_pos w262360 k
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hjm => ?_
  have hjk := (Finset.mem_range.1 hjm).le
  have hj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hb := one_add_mul_le_pow (a := -1 / L) (by rw [le_div_iff₀ w262360]; rw [hL]; linarith) j
  have he : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -1 / L) ^ j := by
    rw [show L ^ k = L ^ j * L ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk],
      show (1 + -1 / L) = (L - 1) / L by field_simp; try ring, div_pow]
    field_simp
    try ring
  have w005394 : (j : ℝ) * (-1 / L) ≥ -1 / 2 := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ w262360]; rw [hL]; linarith
  rw [he]
  nlinarith

set_option linter.unusedVariables false in
theorem v872073 (hc : 0 ≤ c.w464261) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) :
    A.w624801 (w427422 (L ^ k) c.S) α (α * (L ^ k * w322504.w553964 c.S) +
      c.w464261 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  induction k generalizing α with
  | zero =>
    refine (w624801.w986273 (w427422 (L ^ 0) c.S) α).mono (le_of_eq ?_)
    rw [w674267.w934685]
    simp
  | succ k ih =>
    have h := c.v189190 (L - 1) (L ^ k) (ih (α - c.r))
    rw [Nat.sub_add_cancel hL, ← pow_succ] at h
    refine h.mono ?_
    have hH : 0 ≤ ∑ j, Real.binEntropy (w322504.w553964 (c.U j)) :=
      Finset.sum_nonneg fun j _ => w674267.w652205 _
    rw [w588455]
    push_cast [Nat.cast_sub hL, pow_succ]
    unfold w464261
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ k) hH]

theorem w802280 : c.w464261 ≤ 0 := by
  by_contra! hpos
  obtain ⟨B, hB⟩ := w985816 c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c.w464261)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hB.le _ (c.v872073 hpos.le (2 * (k + 1)) (by omega) (k + 1) 0)
  have hs := w442280 (by omega : 0 < k + 1) (L := ((2 * (k + 1) : ℕ) : ℝ)) (by push_cast; ring)
  push_cast at hr hs
  have hp : (0 : ℝ) < (2 * (k + 1)) ^ (k + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le, mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

end v039129

end v746865
end w357961
