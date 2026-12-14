module

public import P.M70871

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w925054
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

theorem w591781 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa only [Pi.smul_apply] using (hm m).const_smul t
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · funext μ
    simp [hz m hm']

theorem w083825 {n r : ℕ} {b c : ℕ → ℝ → ℝ≥0} (hb : w849085 n b) (hc : w849085 n c) (i : Fin (r + 1)) :
    w849085 n (w631223 r b c i) := by
  obtain ⟨w367314, ⟨B, hB⟩, w700477, hbz⟩ := hb
  obtain ⟨w672386, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + C, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ
    exact (measurable_const.mul (w367314 m)).add (w672386 m)
  · simp only [w631223]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hC m μ)
  · simp only [w631223]
    exact add_le_add (mul_le_mul_of_nonneg_left (w700477 m μ) (by positivity)) (hcd m μ)
  · funext μ
    simp [w631223, hbz m hm, hcz m hm]

theorem w602366 {r : ℕ} {a μ : ℝ} (ha : 0 < a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * a) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w920300.w047857.w687699 r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  have w846707 : 0 ≤ 2 * μ / (3 * a) := by positivity
  have w038255 : 2 * μ / (3 * a) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have w802658 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hir : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  simp only [w920300.w047857.w687699]
  nlinarith [mul_nonneg w846707 (sub_nonneg.2 hir), mul_nonneg (sub_nonneg.2 w038255) w802658]

theorem w836381 {n r : ℕ} {a : ℝ} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : w849085 n b)
    (hc : w849085 n c) (hbs : ∀ j μ, b j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * a) (i : Fin (r + 1)) :
    w849085 n (w604572 r a b c i) := by
  obtain ⟨w367314, ⟨B, hB⟩, w700477, hbz⟩ := hb
  obtain ⟨w672386, ⟨C, hC⟩, hcd, hcz⟩ := hc
  have w734129 : ∀ j μ, ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w920300.w047857.w687699 r i).toNNReal * b j μ ≤
      (r : ℝ≥0) * B := by
    intro j μ
    by_cases h0 : b j μ = 0
    · simp [h0]
    obtain ⟨hμ0, hμ1⟩ := hbs j μ h0
    exact mul_le_mul' (w602366 ha hμ0 hμ1 i) (hB j μ)
  refine ⟨fun m => ?_, ⟨C + (r : ℝ≥0) * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w920300.w047857.w687699 r i).toNNReal * b m μ
    exact (w672386 m).add ((Measurable.real_toNNReal (by fun_prop)).mul (w367314 m))
  · simp only [w604572]
    exact add_le_add (hC m μ) (w734129 m μ)
  · simp only [w604572]
    exact add_le_add (hcd m μ) (mul_le_mul_of_nonneg_left (w700477 m μ) (by positivity))
  · funext μ
    simp [w604572, hbz m hm, hcz m hm]

end w920300.v493898.w925054
