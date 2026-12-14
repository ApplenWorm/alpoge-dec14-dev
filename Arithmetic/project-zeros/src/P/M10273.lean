module

public import P.M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w014735

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w282162 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {S' : ℝ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (w386538 Φ β r) : ℝ) → 0 ≤ S' →
    S' ≤ Fintype.card (w386538 Φ β r) * sc.T ^ (1 / 1000 : ℝ) →
    2 / (w841399 h * w288658 β r) + 2 * w883580.w001460 (Fintype.card (w386538 Φ β r) * sc.T ^ (-10 : ℝ)) S' ≤
      C * w648824.v670591 sc 8 * Real.sqrt (Fintype.card (w386538 Φ β r))

theorem w367628 : w282162 := by
  refine ⟨1, 6, by norm_num, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc S' w865784 hR hM1 hS0 hS
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w357003
  set T := sc.T with w954161
  have w879478 : (100 : ℝ) ≤ T := sc.w487912
  have w404670 : 0 < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w646646 : 0 ≤ M := by linarith
  have w463283 : M ≤ T ^ (1 : ℝ) :=
    hR.card_le.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w112154 : T ≤ h := by simpa using hR.env.w935568
  have ha : 2 / (w841399 h * w288658 β r) ≤ 2 / T := by
    rcases Nat.eq_zero_or_pos (w288658 β r) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have hρ : (1 : ℝ) ≤ (w288658 β r : ℝ) := by exact_mod_cast hpos
      have hle : T ≤ w841399 h * w288658 β r := by
        unfold w841399
        nlinarith [mul_nonneg (le_trans w404670.le w112154) (sub_nonneg.2 hρ)]
      exact div_le_div_of_nonneg_left (by norm_num) w404670 hle
  have w551961 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg w646646 (Real.rpow_nonneg w404670.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right w463283 (Real.rpow_nonneg w404670.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
  have w341115 : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul w404670.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hS2 : S' ≤ T ^ (2 : ℝ) := by
    calc S' ≤ M * T ^ (1 / 1000 : ℝ) := hS
      _ ≤ T ^ (1 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul w463283 (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)) (Real.rpow_nonneg w404670.le _)
            (Real.rpow_nonneg w404670.le _)
      _ = T ^ (2 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
  have w438600 : M * T ^ (-10 : ℝ) * S' ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * S' ≤ T ^ (-9 : ℝ) * T ^ (2 : ℝ) :=
          mul_le_mul hτ hS2 hS0 (Real.rpow_nonneg w404670.le _)
      _ = T ^ (-7 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul w404670.le]; norm_num
  have hk : w883580.w001460 (M * T ^ (-10 : ℝ)) S' ≤ 2 * T ^ (-3 : ℝ) := by
    unfold w883580.w001460
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) + M * T ^ (-10 : ℝ) * S')
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have he : T ^ (-1 : ℝ) ≤ w648824.v670591 sc 8 := by
    show T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8))
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have he0 : 0 ≤ w648824.v670591 sc 8 := le_trans (Real.rpow_nonneg w404670.le _) he
  have w630804 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
  have w791868 : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  calc 2 / (w841399 h * w288658 β r) + 2 * w883580.w001460 (M * T ^ (-10 : ℝ)) S'
      ≤ 2 / T + 2 * (2 * T ^ (-3 : ℝ)) := add_le_add ha (by linarith [hk])
    _ ≤ 6 * w648824.v670591 sc 8 := by rw [w791868]; nlinarith
    _ = 6 * w648824.v670591 sc 8 * 1 := by ring
    _ ≤ 6 * w648824.v670591 sc 8 * Real.sqrt M := mul_le_mul_of_nonneg_left w630804 (by positivity)

end w920300.v468098.w014735
