module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w952985

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter w920300.v193216

open Classical

theorem w964559 (w834008 w825489 : ℕ) (C₁ : ℝ) : ∃ C₀ : ℝ, ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (sc : w816080) (Θ : ℝ) (r : ℕ) (ε₁ o M a : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → 1 ≤ r → 0 < ε₁ → 0 ≤ o → 0 ≤ M →
    0 ≤ a → a ≤ 1 →
    a * ((w834008 : ℝ) * ((w825489 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + w648824.v670591 sc 5 + 0 + (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) +
        w648824.v670591 sc 7) * √M) + 2 * 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + w648824.v670591 sc 9) * √M := by
  refine ⟨(w834008 : ℝ) * w825489 + (w834008 : ℝ) * |C₁|, (3 * w834008 + 1) ^ 19683, ?_⟩
  intro C hC c hc sc Θ r ε₁ o M a hΘ hT hr hε ho hM ha0 w350689
  have w077156 : (0 : ℝ) ≤ w834008 := Nat.cast_nonneg _
  have w364377 : (0 : ℝ) ≤ w825489 := Nat.cast_nonneg _
  have w819175 : 0 ≤ C := le_trans (by positivity) hC
  have w251034 : (((3 * w834008 + 1) ^ 19683 : ℕ) : ℝ) ≤ sc.T := by
    have h1 : (3 * w834008 + 1) ^ 19683 ≤ c := hc
    have h2 : c < 100 ^ c := by
      first
        | exact Nat.lt_pow_self (by norm_num)
        | exact Nat.lt_pow_self (by norm_num) c
    have h3 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
    calc (((3 * w834008 + 1) ^ 19683 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
      _ ≤ ((100 ^ c : ℕ) : ℝ) := by exact_mod_cast h2.le
      _ = (100 : ℝ) ^ c := by norm_cast
      _ ≤ Θ ^ c := h3
      _ ≤ sc.T := hT
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have w032394 : ∀ k : ℕ, w648824.v670591 sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun k => rfl
  have hmono : ∀ x y : ℝ, x ≤ y → sc.T ^ x ≤ sc.T ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le w857782 h
  have w574061 : w648824.v670591 sc 5 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [w032394]; exact hmono _ _ (by norm_num)
  have w586233 : w648824.v670591 sc 7 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [w032394]; exact hmono _ _ (by norm_num)
  have w280094 : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2187 : ℝ)) := hmono _ _ (by norm_num)
  have hs0 : 0 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := Real.rpow_nonneg w404670.le _
  have hy0 : 0 ≤ sc.T ^ ((8 : ℝ) / 19683) := Real.rpow_nonneg w404670.le _
  have hy : (3 * (w834008 : ℝ) + 1) ≤ sc.T ^ ((8 : ℝ) / 19683) := by
    have w462571 : (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [← Real.rpow_mul_natCast w404670.le,
        show (8 : ℝ) / 19683 * ((19683 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (3 * (w834008 : ℝ) + 1) ^ (19683 : ℕ) ≤ (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) := by
      rw [w462571]
      calc (3 * (w834008 : ℝ) + 1) ^ (19683 : ℕ) = (((3 * w834008 + 1) ^ 19683 : ℕ) : ℝ) := by norm_cast
        _ ≤ sc.T := w251034
        _ ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ w857782 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 hle
  have w683786 : w648824.v670591 sc 9 = sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [w032394, ← Real.rpow_add w404670]
    congr 1
    norm_num
  have hE : (w834008 : ℝ) * (w648824.v670591 sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + w648824.v670591 sc 7) ≤ w648824.v670591 sc 9 := by
    calc (w834008 : ℝ) * (w648824.v670591 sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + w648824.v670591 sc 7)
        ≤ (w834008 : ℝ) * (3 * sc.T ^ (-(1 / 2187 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) w077156
      _ ≤ (3 * (w834008 : ℝ) + 1) * sc.T ^ (-(1 / 2187 : ℝ)) := by nlinarith
      _ ≤ sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) :=
          mul_le_mul_of_nonneg_right hy hs0
      _ = w648824.v670591 sc 9 := w683786.symm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ (r : ℝ) ^ 3 * √ε₁ := by positivity
  have hB : (0 : ℝ) ≤ (r : ℝ) ^ 2 * o := by positivity
  have h1 : (w834008 : ℝ) * w825489 * ((r : ℝ) ^ 3 * √ε₁) ≤ C * ((r : ℝ) ^ 3 * √ε₁) :=
    mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hC) hA
  have h2 : (w834008 : ℝ) * C₁ * ((r : ℝ) ^ 2 * o) ≤ C * ((r : ℝ) ^ 2 * o) := by
    have hc1 : (w834008 : ℝ) * C₁ ≤ C := by
      have : (w834008 : ℝ) * C₁ ≤ (w834008 : ℝ) * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self _) w077156
      have : (0 : ℝ) ≤ (w834008 : ℝ) * w825489 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hc1 hB
  have w953941 : 0 ≤ w648824.v670591 sc 9 := by rw [w032394]; exact Real.rpow_nonneg w404670.le _
  have hY : (w834008 : ℝ) * ((w825489 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + w648824.v670591 sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + w648824.v670591 sc 7) ≤
      C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + w648824.v670591 sc 9 := by
    nlinarith [h1, h2, hE]
  have hR : 0 ≤ C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + w648824.v670591 sc 9 := by
    have : 0 ≤ C * ((r : ℝ) ^ 3 * √ε₁) := mul_nonneg w819175 hA
    have : 0 ≤ C * ((r : ℝ) ^ 2 * o) := mul_nonneg w819175 hB
    nlinarith
  have w630804 : 0 ≤ √M := Real.sqrt_nonneg _
  have w167856 := mul_le_mul_of_nonneg_right hY w630804
  have w253493 : 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + w648824.v670591 sc 9) * √M := mul_nonneg hR w630804
  rcases le_or_gt 0 ((w834008 : ℝ) * ((w825489 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + w648824.v670591 sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + w648824.v670591 sc 7) * √M) with h | h
  · have := mul_le_of_le_one_left h w350689
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ha0 h.le
    linarith

end w920300.v599355.w952985
