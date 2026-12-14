import P.M70007
import P.M68527
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds

section

noncomputable section

namespace w403962.w525494

open NumberField Module

section Complex

private theorem w175511 (z : ℂ) : ‖w760411 z‖ = 4 * ‖z‖ / ‖1 + z‖ ^ 2 := by
  simp [w760411]

private theorem w110706 {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖w760411 z‖ * ‖z‖ ≤ 16 := by
  have h : ‖z‖ ≤ ‖1 + z‖ + 1 := by simpa using norm_sub_le (1 + z) 1
  rw [w175511, div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem w242080 {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖w760411 z‖ ≤ 16 * ‖z‖ := by
  have h : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  rw [w175511, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (by linarith : 0 ≤ 2 * ‖1 + z‖ - 1)
    (by linarith : 0 ≤ 2 * ‖1 + z‖ + 1))]

private theorem w659065 {d : ℕ} {z : ℂ} (hz : 2 * 16 ^ d < ‖z‖) :
    ∀ m < d, ‖w760411^[m + 1] z‖ * ‖z‖ ≤ 16 ^ (m + 1) := by
  have w306891 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero => intro _; simpa using w110706 (by linarith)
  | succ m ih =>
    intro hm
    have w405475 := ih (by omega)
    have w462571 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hm
    have w740289 : ‖w760411^[m + 1] z‖ ≤ 1 / 2 := by
      by_contra! hc
      nlinarith
    rw [Function.iterate_succ_apply']
    calc ‖w760411 (w760411^[m + 1] z)‖ * ‖z‖ ≤ 16 * ‖w760411^[m + 1] z‖ * ‖z‖ := by
          gcongr; exact w242080 w740289
      _ ≤ 16 * 16 ^ (m + 1) := by rw [mul_assoc]; gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

private theorem w173654 {d i j : ℕ} {z : ℂ} (hij : i < j) (w080892 : j ≤ i + d)
    (hi : 2 * 16 ^ d < ‖w760411^[i] z‖) : ‖w760411^[j] z‖ ≤ 2 * 16 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
  rw [Function.iterate_add_apply]
  have hb := w659065 hi m (by omega)
  have w462571 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have w306891 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  by_contra! hc
  nlinarith

end Complex

private theorem w924740 (d : ℕ) :
    (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 3 :=
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  calc (2 : ℝ) * 16 ^ d ≤ Real.exp 1 * (Real.exp 1 ^ 3) ^ d := by
        gcongr; linarith
    _ = Real.exp (3 * d + 1) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

private theorem w543098 {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Semiconj φ w760411 w760411 := fun X => by
  simp [w760411, map_ofNat]

section Field

variable {F : Type} [Field F]

private theorem w181061 (w : InfinitePlace F) (k : ℕ) (x : F) :
    w (w760411^[k] x) = ‖w760411^[k] (w.embedding x)‖ := by
  rw [← InfinitePlace.norm_embedding_eq, (w543098 w.embedding).iterate_right k x]

variable [NumberField F]

private theorem w691239 {X : F} (h : 5 ≤ w351061.ht X) :
    X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold w351061.ht at h <;>
    norm_num [Height.logHeight₁_neg] at h

private theorem w249485 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem w109985 (x : F) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    w (w760411^[k] x) ≤ 2 * 16 ^ finrank ℚ F := by
  by_contra! h
  choose g hg using fun k : Fin (finrank ℚ F + 1) => h k (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨i, j, w713276, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa using Nat.lt_succ_of_le (w249485 (F := F)))
  wlog hij : i < j generalizing i j
  · exact this j i w713276.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) w713276.symm)
  have hi := hg i
  have hj := hg j
  rw [w181061] at hi hj
  rw [← heq] at hj
  exact (w173654 (Fin.lt_def.mp hij) (by omega) hi).not_gt hj

private theorem w652088 (x : F) (hx : 5 ≤ w351061.ht x) (k : ℕ) :
    w351061.ht x ≤ w351061.ht (w760411^[k] x) ∧
      w351061.ht (w760411^[k] x) + 5 ≤ 2 ^ k * (w351061.ht x + 5) ∧
      w351061.ht x - w351061.w647290 x - 7 * k ≤
        w351061.ht (w760411^[k] x) - w351061.w647290 (w760411^[k] x) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id]
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, w974735, w328243⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := w691239 (hx.trans hle)
    have hH := w693243 _ hm1
    have hN := w976573 _ h0 h1 hm1
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    refine ⟨by linarith [hH.1], by linarith [hH.2], by linarith [hH.1]⟩

end Field

private theorem w580638 {d k : ℕ} (hk : k ≤ d) {δ h n H N : ℝ} (w522544 : 0 ≤ δ)
    (hh : 5 ≤ h) (hn : n ≤ (1 - δ) * h) (hH : H + 5 ≤ 2 ^ k * (h + 5))
    (w328243 : h - n - 7 * k ≤ H - N) : δ / 2 ^ (d + 2) * H - (7 * d + 5) ≤ H - N := by
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have w186242 : (2 : ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk
  have w830699 : H ≤ 2 ^ d * (h + 5) := by
    nlinarith [mul_le_mul_of_nonneg_right w186242 (by linarith : (0 : ℝ) ≤ h + 5)]
  have hc : δ / 2 ^ (d + 2) * H ≤ δ * (h + 5) / 4 :=
    calc _ ≤ δ / 2 ^ (d + 2) * (2 ^ d * (h + 5)) := by gcongr
      _ = δ * (h + 5) / 4 := by rw [pow_add]; field_simp; ring
  nlinarith [mul_nonneg w522544 (by linarith : 0 ≤ h)]

theorem w945805 {F : Type} [Field F] [NumberField F] (x : F) (δ : ℝ)
    (w522544 : 0 ≤ δ) (w785169 : δ ≤ 1) (w062432 : w351061.w647290 x ≤ (1 - δ) * w351061.ht x)
    (hx : 5 ≤ w351061.ht x) :
    ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
      w351061.ht x ≤ w351061.ht X ∧
      δ / 2 ^ (finrank ℚ F + 2) * w351061.ht X - (7 * finrank ℚ F + 5) ≤
        w351061.ht X - w351061.w647290 X := by
  obtain ⟨k, hk, hw⟩ := w109985 x
  obtain ⟨hle, w974735, w328243⟩ := w652088 x hx k
  obtain ⟨h0, h1, -⟩ := w691239 (hx.trans hle)
  exact ⟨w760411^[k] x, h0, h1, fun w => (hw w).trans (w924740 _), hle,
    w580638 hk w522544 hx w062432 w974735 w328243⟩

end w403962.w525494
