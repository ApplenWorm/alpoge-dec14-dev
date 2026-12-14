module

public import P.M11322

@[expose] public section

noncomputable section
namespace w883580.v602443

theorem w803424 {β B a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 2 = B * √B) (hB0 : 0 ≤ B) (ha : 0 < a)
    (w041845 : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have w814361 : 0 < β := by linarith
  have w437587 : 0 < Λ := by rw [hΛ]; positivity
  have w983743 : Λ * ϱ = 2 * β * a := by rw [hΛ]; field_simp
  have hs0 : 0 ≤ √(ε / Λ) := Real.sqrt_nonneg _
  have w344415 : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (div_nonneg hε w437587.le)
  have w335074 : ε = Λ * √(ε / Λ) ^ 2 := by rw [w344415]; field_simp
  generalize √(ε / Λ) = s at hs0 w335074 ht
  have hw0 : 0 ≤ 2 * a / Λ + 8 * s := by positivity
  have w895881 : t ≤ √B * (2 * a / Λ + 8 * s) := by
    have h1 : t ^ 2 ≤ (√B * (2 * a / Λ + 8 * s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB0]; exact ht
    have h2 : 0 ≤ √B * (2 * a / Λ + 8 * s) := mul_nonneg (Real.sqrt_nonneg _) hw0
    nlinarith
  have w014696 : B * a * t ≤ a * β ^ 2 * (2 * a / Λ + 8 * s) := by
    have := mul_le_mul_of_nonneg_left w895881 (by positivity : (0 : ℝ) ≤ B * a)
    rw [hB]
    calc B * a * t ≤ B * a * (√B * (2 * a / Λ + 8 * s)) := this
      _ = a * (B * √B) * (2 * a / Λ + 8 * s) := by ring
  have w536068 : a * β ^ 2 * (2 * a / Λ) = β * a * ϱ := by
    rw [hΛ]; field_simp
  have hε' : 8 * β ^ 2 * ε * ϱ = 16 * β ^ 3 * a * s ^ 2 := by
    calc 8 * β ^ 2 * ε * ϱ = 8 * β ^ 2 * s ^ 2 * (Λ * ϱ) := by rw [w335074]; ring
      _ = 16 * β ^ 3 * a * s ^ 2 := by rw [w983743]; ring
  have w036682 : 8 * a * β ^ 2 * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    have hsq : 0 ≤ β * a * (ϱ - 4 * β * s) ^ 2 := by positivity
    have h3 : 8 * a * β ^ 2 * s * ϱ ≤ (β * a * ϱ + 8 * β ^ 2 * ε) * ϱ := by nlinarith
    exact le_of_mul_le_mul_right h3 w041845
  have w117673 : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by
    calc Λ / 2 * ϱ ^ 2 = (Λ * ϱ) * ϱ / 2 := by ring
      _ = β * a * ϱ := by rw [w983743]; ring
  have w343387 : ε ≤ β ^ 2 * ε := by
    have : (1 : ℝ) ≤ β ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem w688773 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have hx : 1 ≤ R * B * a := by
    have : 1 ≤ R * B := by nlinarith
    nlinarith
  have w674354 : 1 ≤ B * a ^ 2 := by nlinarith
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * B * a ^ 2 by positivity)
  have hc1 : (1 : ℝ) ≤ ⌈2 * B * a ^ 2⌉₊ := by
    have : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have h1 : 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 6 * (R * B * a ^ 2) := by nlinarith
  have h2 : R * B * a ^ 2 ≤ (R * B * a) ^ 2 := by
    have : 1 ≤ R * B := by nlinarith
    have h0 : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith
  have h3 : 6 * (R * B * a) ^ 2 ≤ (2 + R * B * a) ^ 4 := by
    have e1 : (R * B * a) ^ 2 ≤ (2 + R * B * a) ^ 2 := by nlinarith
    have e2 : (9 : ℝ) ≤ (2 + R * B * a) ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 < 2 * R * ⌈2 * B * a ^ 2⌉₊ := by positivity
  calc Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ Real.log ((2 + R * B * a) ^ 4) :=
        Real.log_le_log hpos (by nlinarith)
    _ = 4 * Real.log (2 + R * B * a) := by rw [Real.log_pow]; norm_num

theorem w765330 {B : ℝ} (hB : 1 ≤ B) :
    ((B ^ (3 / 4 : ℝ)) ^ 2 = B ^ (3 / 2 : ℝ)) ∧ (B ^ (3 / 2 : ℝ) = B * √B) ∧ 1 ≤ B ^ (3 / 4 : ℝ) ∧
      B ^ (3 / 4 : ℝ) ≤ B ∧ B ≤ B ^ (3 / 2 : ℝ) := by
  have hB0 : 0 ≤ B := by linarith
  refine ⟨?_, ?_, Real.one_le_rpow hB (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  · calc B ^ (3 / 4 : ℝ) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = B := Real.rpow_one B
  · calc B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
      _ ≤ B ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)

end w883580.v602443
