module
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

namespace w304601

theorem w193728 {t e : ℝ} {k : ℕ} (ht : 1 ≤ t) (he : e ≤ k) : t ^ e ≤ t ^ k :=
  (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq (Real.rpow_natCast t k)

theorem v536114 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)
  linarith

theorem w419725 {x A₁ η : ℝ} {k₀ : ℤ} (hx : 1 ≤ x) (hη : 0 < η) (w387727 : η ≤ 1)
    (hk : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋) : Real.exp (-(k₀ * η)) ≤ 3 * x ^ A₁ := by
  have hxpos : 0 < x := by linarith
  have hfl := Int.sub_one_lt_floor (Real.log (x ^ (-A₁)) / η)
  rw [← hk] at hfl
  have hq : Real.log (x ^ (-A₁)) / η * η = Real.log (x ^ (-A₁)) := div_mul_cancel₀ _ hη.ne'
  have w463900 : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hxpos _
  have h1 : (Real.log (x ^ (-A₁)) / η - 1) * η < (k₀ : ℝ) * η := mul_lt_mul_of_pos_right hfl hη
  rw [sub_mul, hq, w463900, one_mul] at h1
  have h2 : -((k₀ : ℝ) * η) ≤ A₁ * Real.log x + η := by linarith
  have h3 : Real.exp η ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.2 w387727
    linarith
  calc Real.exp (-((k₀ : ℝ) * η)) ≤ Real.exp (A₁ * Real.log x + η) := Real.exp_le_exp.2 h2
    _ = x ^ A₁ * Real.exp η := by rw [Real.exp_add, Real.rpow_def_of_pos hxpos, mul_comm A₁]
    _ ≤ x ^ A₁ * 3 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hxpos.le _)
    _ = 3 * x ^ A₁ := mul_comm _ _

end w304601

theorem w802566 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      (w700772 ^ 25 ≤ (N₀ * κ : ℕ)) ∧
      (side * Real.log 2 ≤ w700772) ∧
      (C ≤ w938284) ∧
      ((x ^ (-A₁))⁻¹ ≤ w938284) ∧
      (side * Real.log 2 ≤ w938284) ∧
      (w700772 ^ C * (N₀ * κ : ℕ) ≤ w938284) ∧
      (Real.exp (-(k₀ * η)) ≤ w172159) ∧
      (w172159 ^ (25 * C) ≤ N') ∧
      (eq' * Real.log 2 ≤ w172159) ∧
      (w938284 ^ C ≤ w172159) ∧
      (Real.exp (-(k₀ * η)) ≤ w750103) ∧
      (eq₂ * Real.log 2 ≤ w750103) ∧
      (w172159 ^ C * N' ≤ w750103) ∧
      ((10 * (w172159 ^ C * N') + w750103 ^ C) ^ 2 ≤ N'') := by
  intro C cp ϑ A₁ a c
  refine ⟨0, fun w364621 _ B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := w560592 C cp ϑ A₁ a
  refine ⟨max x₀ 100, ?_⟩
  intro x hx η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw T h Y E ρ o ε U δ _
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have w117650 : (100 : ℝ) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨w601481, h12, h23, w341115, -, w368485, -, w169478, -, -, -, -, -, w910240, -, -, -, -, w660189, -⟩ :=
    hx₀ x hx0 η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw
  have hxpos : 0 < x := by linarith
  have w882960 : 100 ≤ w700772 := w117650.trans w601481
  have w517743 : 100 ≤ w938284 := w882960.trans h12
  have w069241 : 100 ≤ w172159 := w517743.trans h23
  have w966632 : 0 < w700772 := by linarith
  have w557774 : 0 < w172159 := by linarith
  have hA₁ : 20 ≤ A₁ := h0.w042738
  have hC : 1 ≤ C := h0.w524779
  have hK : C + 2 * A₁ + 30 ≤ (w219224 C A₁ : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 := Nat.le_ceil A₁
    simp only [w219224]
    push_cast
    linarith
  have e2 : w938284 = w700772 ^ w219224 C A₁ := by rw [hw.w014974, hw.w234438, w897044]
  have w694113 : w172159 = w938284 ^ w219224 C A₁ := by rw [hw.w442499, hw.w014974, w545642]
  have w033666 : w750103 = w172159 ^ (30 * w219224 C A₁) := by rw [hw.w191272, hw.w442499, w747401]
  have w203211 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w588376 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w800976 : (side : ℝ) * Real.log 2 ≤ w700772 := by
    have := mul_le_mul_of_nonneg_left w203211 (Nat.cast_nonneg side : (0 : ℝ) ≤ side)
    linarith
  have heq : eq' ≤ side := by rw [hw.eq_eq]; exact Nat.sub_le _ _
  have w549954 : eq₂ ≤ side := by rw [hw.w780560]; exact (Nat.sub_le _ _).trans heq
  have w890153 : ∀ k : ℕ, k ≤ side → (k : ℝ) * Real.log 2 ≤ w700772 := fun k hk =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) w588376).trans w800976
  have hy : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hxpos.le, inv_inv]
  have hxA : 100 ≤ x ^ A₁ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith : (1 : ℝ) ≤ A₁)
    rw [Real.rpow_one] at this
    linarith
  have w944147 : (x ^ A₁) ^ 2 ≤ κ := by
    rw [hw.w219194, w927159, hy]
    exact Nat.le_ceil _
  have w215941 : (κ : ℝ) ≤ 2 * (x ^ A₁) ^ 2 := by
    rw [hw.w219194, w927159, hy]
    exact w304601.v536114 (by nlinarith)
  have w343519 : w700772 ^ 25 ≤ N₀ := by
    rw [hw.w026254, v989661, ← hw.w234438]
    exact Nat.le_ceil _
  have w418942 : 1 ≤ w700772 ^ 25 := one_le_pow₀ (by linarith)
  have w473756 : (N₀ : ℝ) ≤ 2 * w700772 ^ 25 := by
    rw [hw.w026254, v989661, ← hw.w234438]
    exact w304601.v536114 w418942
  have w153385 : (1 : ℝ) ≤ κ := by exact_mod_cast w169478
  have w083301 : ((N₀ * κ : ℕ) : ℝ) = N₀ * κ := Nat.cast_mul _ _
  have w856536 : (κ : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [w083301]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have w704617 : w700772 ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [w083301]
    exact w343519.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w153385)
  have hsq : x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
  have h4 : (x ^ (-A₁))⁻¹ ≤ w938284 := by
    rw [hy]
    linarith
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h0.w835297
  have w387727 : η ≤ 1 :=
    h0.w551512.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have w354342 : Real.exp (-(k₀ * η)) ≤ w172159 := by
    have := w304601.w419725 (by linarith) hη w387727 hw.k₀_eq
    have h3 : 3 * x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
    linarith
  have hu : x ^ A₁ ≤ w700772 ^ A₁ := Real.rpow_le_rpow hxpos.le w601481 (by linarith)
  have w960908 : 0 ≤ x ^ A₁ := Real.rpow_nonneg hxpos.le _
  have w573381 : 0 ≤ w700772 ^ C := Real.rpow_nonneg w966632.le _
  have hw' : 0 ≤ w700772 ^ A₁ := Real.rpow_nonneg w966632.le _
  have w982766 : (κ : ℝ) ≤ 2 * (w700772 ^ A₁ * w700772 ^ A₁) := by
    have := pow_le_pow_left₀ w960908 hu 2
    rw [sq (w700772 ^ A₁)] at this
    linarith
  have w911673 : w700772 ^ C * ((N₀ * κ : ℕ) : ℝ) ≤ w938284 := by
    have w462571 : w700772 ^ (C + A₁ + A₁ + 27) = w700772 ^ C * w700772 ^ A₁ * w700772 ^ A₁ * w700772 ^ (27 : ℕ) := by
      rw [Real.rpow_add w966632, Real.rpow_add w966632, Real.rpow_add w966632,
        show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have w110434 : (4 : ℝ) ≤ w700772 ^ 2 := by nlinarith
    have w728137 : (N₀ : ℝ) * κ ≤ (2 * w700772 ^ 25) * (2 * (w700772 ^ A₁ * w700772 ^ A₁)) :=
      mul_le_mul w473756 w982766 (Nat.cast_nonneg _) (by linarith)
    rw [w083301, e2]
    calc w700772 ^ C * ((N₀ : ℝ) * κ) ≤ w700772 ^ C * ((2 * w700772 ^ 25) * (2 * (w700772 ^ A₁ * w700772 ^ A₁))) :=
          mul_le_mul_of_nonneg_left w728137 w573381
      _ = 4 * (w700772 ^ 25 * (w700772 ^ C * w700772 ^ A₁ * w700772 ^ A₁)) := by ring
      _ ≤ w700772 ^ 2 * (w700772 ^ 25 * (w700772 ^ C * w700772 ^ A₁ * w700772 ^ A₁)) :=
          mul_le_mul_of_nonneg_right w110434
            (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg w573381 hw') hw'))
      _ = w700772 ^ (C + A₁ + A₁ + 27) := by rw [w462571]; ring
      _ ≤ w700772 ^ w219224 C A₁ := w304601.w193728 (by linarith) (by linarith)
  have w895287 : w172159 ^ (25 * C) ≤ N' := by
    rw [hw.w771461, v551004, ← hw.w442499]
    exact Nat.le_ceil _
  have w429335 : 1 ≤ w172159 ^ (25 * C) := Real.one_le_rpow (by linarith) (by linarith)
  have hN'le : (N' : ℝ) ≤ 2 * w172159 ^ (25 * C) := by
    rw [hw.w771461, v551004, ← hw.w442499]
    exact w304601.v536114 w429335
  have h13 : w172159 ^ C * N' ≤ w750103 := by
    have w677075 : 0 ≤ w172159 ^ C := Real.rpow_nonneg w557774.le _
    have w462571 : w172159 ^ (1 + C + 25 * C) = w172159 * (w172159 ^ C * w172159 ^ (25 * C)) := by
      rw [Real.rpow_add w557774, Real.rpow_add w557774, Real.rpow_one]
      ring
    rw [w033666]
    calc w172159 ^ C * (N' : ℝ) ≤ w172159 ^ C * (2 * w172159 ^ (25 * C)) := mul_le_mul_of_nonneg_left hN'le w677075
      _ = 2 * (w172159 ^ C * w172159 ^ (25 * C)) := by ring
      _ ≤ w172159 * (w172159 ^ C * w172159 ^ (25 * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg w677075 (by linarith))
      _ = w172159 ^ (1 + C + 25 * C) := w462571.symm
      _ ≤ w172159 ^ (30 * w219224 C A₁) := w304601.w193728 (by linarith) (by push_cast; linarith)
  have w428469 : (10 * (w172159 ^ C * N') + w750103 ^ C) ^ 2 ≤ N'' := by
    rw [hw.w522047, w570428, ← hw.w771461, ← hw.w442499, ← hw.w191272]
    exact Nat.le_ceil _
  have w754179 : w938284 ^ C ≤ w172159 := by
    rw [w694113]
    exact w304601.w193728 (by linarith only [w517743]) (by linarith only [hK, hA₁])
  exact ⟨w704617, w800976, w660189.trans (w601481.trans h12), h4, w800976.trans h12, w911673, w354342, w895287,
    (w890153 eq' heq).trans (h12.trans h23), w754179, w354342.trans w341115,
    (w890153 eq₂ w549954).trans (h12.trans (h23.trans w341115)), h13, w428469⟩

end w920300.v599355.w148757.w361931
