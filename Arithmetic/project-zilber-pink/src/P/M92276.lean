module
public import P.M70160
public import P.M48908
public import P.M83872
public import P.M28411

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

private theorem w619608 {w046264 : ℝ} (hL : 0 ≤ w046264) : (v880516 w046264 : ℝ) ≤ 4 * w046264 + 1 := by
  unfold v880516
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * w046264 by linarith)
  linarith

private theorem w967848 {w046264 : ℝ} : 4 * w046264 ≤ v880516 w046264 := Nat.le_ceil _

private theorem w336889 {w046264 : ℝ} (hL : 100 ≤ w046264) : 3 ≤ w604472 w046264 := by
  unfold w604472 v880516
  have : 1 ≤ ⌈4 * w046264⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem w088550 {w046264 : ℝ} (hL : 100 ≤ w046264) : (w604472 w046264 : ℝ) ≤ w046264 ^ 2 := by
  unfold w604472
  push_cast
  have := w619608 (show 0 ≤ w046264 by linarith)
  nlinarith

private theorem w453167 {w046264 : ℝ} (hL : 100 ≤ w046264) {c₀ w930378 : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * w046264 + 1) :
    w046264 ^ c₀ + (2 * N + 1) * (360 * w046264 + 2 + w046264 ^ w930378) ≤ w046264 ^ (max c₀ w930378 + 5) ∧
      w046264 ^ c₀ + (12 * N + 2) ≤ w046264 ^ (max c₀ w930378 + 5) := by
  have w831488 : (1 : ℝ) ≤ w046264 := by linarith
  set M := max c₀ w930378
  set A := w046264 ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ w831488
  have w569935 : w046264 ≤ A := by
    calc w046264 = w046264 ^ 1 := (pow_one w046264).symm
      _ ≤ A := pow_le_pow_right₀ w831488 (by omega)
  have w705139 : w046264 ^ 2 ≤ A := pow_le_pow_right₀ w831488 (by omega)
  have w348980 : w046264 ^ c₀ ≤ A := pow_le_pow_right₀ w831488 (by omega)
  have w231906 : w046264 ^ w930378 ≤ A := pow_le_pow_right₀ w831488 (by omega)
  have w304652 : w046264 * w046264 ^ w930378 ≤ A := by
    calc w046264 * w046264 ^ w930378 = w046264 ^ (w930378 + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ w831488 (by omega)
  have w643367 : (10 : ℝ) ^ 6 ≤ w046264 ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ w046264 ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : w046264 ^ (M + 5) = A * w046264 ^ 3 := by rw [hA, ← pow_add]
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w214987 : (0 : ℝ) ≤ w046264 ^ w930378 := by positivity
  have w751357 : (0 : ℝ) ≤ 360 * w046264 + 2 + w046264 ^ w930378 := by positivity
  have h1 : (2 * N + 1) * (360 * w046264 + 2 + w046264 ^ w930378) ≤ (8 * w046264 + 3) * (360 * w046264 + 2 + w046264 ^ w930378) :=
    mul_le_mul_of_nonneg_right (by linarith) w751357
  have w155998 : 4000 * A ≤ A * w046264 ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem w097265 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    w.w913560 ω S G → w.w809109 ≤ w046264 → 100 ≤ w046264 → Real.log S ≤ w046264 → (∀ P ∈ ω.S, Real.log P ≤ w046264) →
    w046264 ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * w046264 →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => e₀ (μ / l)) β (fun _ => b ^ 6)
      (l * w046264 ^ c₀) (w046264 ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], w.w323743 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w913031 w046264 e₀ (μ / l)) β
        (fun _ => q) (l * (∫ x, (w913031 w046264 e₀ x : ℝ)) * Real.log q + l * w046264 ^ c) (w046264 ^ c / S) := by
  obtain ⟨w930378, hD⟩ := v887503.w075838 L
  refine ⟨max c₀ w930378 + 5, ?_⟩
  intro w ω β S G w046264 l b _ e₀ hreg w916902 hL w147088 w011886 hLc hl w726199 w464893 hem he1 hex w162504 w224255 hbL hbase q _ w604799 hbq hq
  set c := max c₀ w930378 + 5 with hc
  have w831488 : (1 : ℝ) ≤ w046264 := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have w224482 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have w883605 : w046264 ≤ w046264 ^ c := le_self_pow₀ w831488 (by omega)
  have w536334 : w046264 ^ w930378 ≤ S := le_trans (pow_le_pow_right₀ w831488 (by omega)) (hLc.trans w224482)
  have w779806 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [w011886 P hP]
  have hs : v887503.w192698 w ω S G w046264 l b w930378 (w604472 w046264) :=
    { reg := hreg, w040334 := w916902, w513889 := w336889 hL, w205866 := w088550 hL, w388409 := hL, w164282 := w147088,
      w238782 := w011886, w807023 := w536334, w458235 := hl, w570789 := w726199, w794754 := w464893, w399915 := w224255, bL := hbL, step := hD,
      shrink := v887503.w476660 hreg w779806 }
  clear hD
  have he₀ : v887503.w496956 l e₀ := ⟨hem, he1, hex, w162504⟩
  have w308160 := hs.w257669
  have w062400 := hs.w876729
  have w535042 : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : v887503.v601406 w ω S l e₀ β (b ^ 6) (l * w046264 ^ c₀) (w046264 ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [v887503.w547482 w308160.le e₀, Real.log_nonneg w535042], le_rfl⟩
  set N := v880516 w046264 with w902749
  have w188591 : (N : ℝ) ≤ 4 * w046264 + 1 := w619608 (by linarith)
  have w880662 : 4 * w046264 ≤ N := w967848
  have w404545 : S ^ (1 / 4 : ℝ) ≤ Real.exp (w046264 / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have w287166 : Real.exp (w046264 / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have w761054 : (0 : ℝ) < 2 ^ N := by positivity
  have w854262 : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨w724196, w236029⟩ := w453167 hL (c₀ := c₀) (w930378 := w930378) w188591
  have w181283 : 180 * w046264 ≤ w046264 ^ c := by
    have w300559 : w046264 ^ 3 ≤ w046264 ^ c := pow_le_pow_right₀ w831488 (by omega)
    have h2 : 180 ≤ w046264 * w046264 := by nlinarith
    have : 180 * w046264 ≤ w046264 ^ 3 := by
      calc 180 * w046264 ≤ (w046264 * w046264) * w046264 := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = w046264 ^ 3 := by ring
    linarith
  have w137266 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hU : hs.U = l * (360 * w046264 + 2 + w046264 ^ w930378) := rfl
  have w755456 : 2 * l * S ^ (1 / 4 : ℝ) + (l * w046264 ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * w046264 ^ c₀ + (2 * N + 1) * (l * (360 * w046264 + 2 + w046264 ^ w930378)) =
        l * (w046264 ^ c₀ + (2 * N + 1) * (360 * w046264 + 2 + w046264 ^ w930378)) := by ring
    rw [this]
    have w284934 : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
    have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
    have w482674 : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
      have w570746 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w284934 3
      have w033666 : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
      calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
        _ = S := by rw [← w033666, ← hSt]
    nlinarith [mul_le_mul_of_nonneg_left w724196 w308160.le, mul_le_mul_of_nonneg_left hLc w308160.le]
  have w117673 : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have w849485 : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have w745764 : w046264 ^ c₀ / S + (12 * N + 2) / S ≤ w046264 ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right w236029 hS0.le
  have w148147 : w046264 ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine w745764.trans ?_
    rw [div_le_iff₀ hS0, w117673]
    exact hLc.trans w849485
  have w400209 : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, w032394⟩ := hs.v872073 he₀ h0 q hbq hq w854262 w137266 w224482 w755456 w148147 w400209
  refine v887503.w463491 w hH ?_ (w032394.trans w745764)
  rw [hU] at hB
  unfold v887503.w704323 at hB
  have : l * w046264 ^ c₀ + (2 * N + 1) * (l * (360 * w046264 + 2 + w046264 ^ w930378)) ≤ l * w046264 ^ c := by
    have e1 : l * w046264 ^ c₀ + (2 * N + 1) * (l * (360 * w046264 + 2 + w046264 ^ w930378)) =
        l * (w046264 ^ c₀ + (2 * N + 1) * (360 * w046264 + 2 + w046264 ^ w930378)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left w724196 w308160.le
  have e2 : l * (∫ x, (w913031 w046264 e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((w734125 (w604472 w046264))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end w883580.Field.v690086
