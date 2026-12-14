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

theorem w511849 (w825489 w908345 : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (T ε₁ : ℝ) (κ r q₁ q' : ℕ), 100 ≤ T → 0 < ε₁ → ε₁ ≤ 1 / 10 → 1 ≤ r → 1 ≤ κ → 1 ≤ q₁ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ q' → (C / ε₁) ^ (2 * r) * T ^ c ≤ q₁ →
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ q' ∧ ((w825489 : ℝ) / ε₁) ^ (2 * r) * ((κ : ℝ) * r) ^ w825489 * T ^ w908345 ≤ N ∧
      (N : ℝ) * (w825489 : ℝ) ^ r * ((κ : ℝ) * r) ^ w825489 * T ^ 4 ≤ q' ∧
      (q₁ : ℝ) * (w825489 : ℝ) ^ r * ((κ : ℝ) * r) ^ w825489 * T ^ w908345 ≤ N ∧ ((w825489 : ℝ) / ε₁) ^ r * T ^ w908345 ≤ q₁ := by
  refine ⟨(w825489 : ℝ) + 1, by have : (0 : ℝ) ≤ w825489 := Nat.cast_nonneg _; linarith, w908345 + 5, ?_⟩
  intro C hC c hc T ε₁ κ r q₁ q' hT hε hε' hr hκ hq₁ hq' w434895
  have w077156 : (0 : ℝ) ≤ w825489 := Nat.cast_nonneg _
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w821773 : (1 : ℝ) ≤ C := by linarith
  have w825135 : (w825489 : ℝ) ≤ C := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (w825489 : ℝ) 1 := ⟨_, rfl⟩
  have hD1 : (1 : ℝ) ≤ D := hD ▸ le_max_right _ _
  have w134881 : D ≤ C := hD ▸ max_le w825135 w821773
  have w423201 : (w825489 : ℝ) ≤ D := hD ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (κ : ℝ) * r := ⟨_, rfl⟩
  have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA1 : (1 : ℝ) ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le w169478 hr1
  have w094685 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  rw [Nat.cast_mul, ← hA] at hq'
  rw [← hA]
  have w168624 : (1 : ℝ) ≤ C / ε₁ := by rw [le_div_iff₀ hε]; linarith
  have w236722 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ w857782
  have w901895 : T ^ w908345 ≤ T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w403068 : ((w825489 : ℝ) / ε₁) ^ r ≤ (C / ε₁) ^ (2 * r) :=
    (pow_le_pow_left₀ (div_nonneg w077156 hε.le) (div_le_div_of_nonneg_right w825135 hε.le) r).trans
      (pow_le_pow_right₀ w168624 (by omega))
  have w204890 : ((w825489 : ℝ) / ε₁) ^ (2 * r) ≤ q₁ :=
    calc ((w825489 : ℝ) / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
          pow_le_pow_left₀ (div_nonneg w077156 hε.le) (div_le_div_of_nonneg_right w825135 hε.le) _
      _ ≤ (C / ε₁) ^ (2 * r) * T ^ c := le_mul_of_one_le_right (by positivity) w236722
      _ ≤ q₁ := w434895
  have w378662 : (1 : ℝ) ≤ D ^ r := one_le_pow₀ hD1
  have w428395 : (1 : ℝ) ≤ A ^ w825489 := one_le_pow₀ hA1
  have w560523 : (1 : ℝ) ≤ T ^ w908345 := one_le_pow₀ w857782
  have w258905 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ w857782
  have w662949 : (w825489 : ℝ) ^ r ≤ D ^ r := pow_le_pow_left₀ w077156 w423201 r
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (q₁ : ℝ) * D ^ r * A ^ w825489 * T ^ w908345 := ⟨_, rfl⟩
  have hX1 : (1 : ℝ) ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w094685 w378662) w428395) w560523
  have w966046 : (0 : ℝ) ≤ X := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈X⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N, by omega, ?_⟩
  have hNX : X ≤ (N : ℝ) := by rw [hN]; push_cast; linarith [Nat.le_ceil X]
  have w360284 : (N : ℝ) ≤ 3 * X := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one w966046]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = D ^ r * A ^ w825489 * T ^ 4 := ⟨_, rfl⟩
  have w203289 : (1 : ℝ) ≤ F := hF ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le w378662 w428395) w258905
  have w137697 : 3 * X * F ≤ q' := by
    have e1 : 3 * X * F = q₁ * (D ^ r * D ^ r) * (A ^ w825489 * A ^ w825489) * (3 * (T ^ w908345 * T ^ 4)) := by
      rw [hX, hF]; ring
    have w747348 : D ^ r * D ^ r ≤ C ^ (2 * r) := by
      rw [← pow_add, two_mul]; exact pow_le_pow_left₀ (by linarith) w134881 _
    have w583709 : A ^ w825489 * A ^ w825489 ≤ A ^ (2 * C) := by
      rw [← pow_add, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA1
      push_cast; linarith
    have w462446 : 3 * (T ^ w908345 * T ^ 4) ≤ T ^ (2 * c) := by
      rw [← pow_add]
      calc 3 * T ^ (w908345 + 4) ≤ T * T ^ (w908345 + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ (w908345 + 5) := by ring
        _ ≤ T ^ (2 * c) := pow_le_pow_right₀ w857782 (by omega)
    have w190203 : (0 : ℝ) ≤ q₁ := by linarith
    have w671926 : (0 : ℝ) ≤ A := by linarith
    rw [e1]
    refine le_trans ?_ hq'
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left w747348 w190203) w583709 (by positivity)
      (by positivity)) w462446 (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg w671926 _))
  have w767234 : (0 : ℝ) ≤ A ^ w825489 := by linarith
  have w018059 : (0 : ℝ) ≤ T ^ w908345 := by linarith
  have w462345 : (0 : ℝ) ≤ T ^ 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (N : ℝ) ≤ 3 * X := w360284
      _ ≤ 3 * X * F := le_mul_of_one_le_right (by linarith) w203289
      _ ≤ q' := w137697
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (w204890.trans (le_mul_of_one_le_right (by linarith) w378662)) w767234) w018059
  · calc (N : ℝ) * (w825489 : ℝ) ^ r * A ^ w825489 * T ^ 4 = N * ((w825489 : ℝ) ^ r * A ^ w825489 * T ^ 4) := by ring
      _ ≤ 3 * X * F := by
          rw [hF]
          exact mul_le_mul w360284 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w662949 w767234)
            w462345) (by positivity) (by linarith)
      _ ≤ q' := w137697
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left w662949 (by linarith)) w767234) w018059
  · exact le_trans (mul_le_mul w403068 w901895 w018059 (by positivity)) w434895

end w920300.v599355.w952985
