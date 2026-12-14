module
public import P.M49943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace v265048

private lemma w212931 {S : ℝ} (hS : 0 < S) (k : ℕ) : S⁻¹ ^ k * S ^ k = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ hS.ne', one_pow]

theorem w808357 {m q S : ℝ} (hS : 0 < S) (hm : 0 ≤ m) (h : 4 * m * S ^ 20 ≤ q) : m / q ≤ v918804 S / 4 := by
  have hτ : 0 ≤ v918804 S := by unfold v918804; positivity
  rcases hm.eq_or_lt with rfl | hm'
  · simpa using div_nonneg hτ (by norm_num : (0 : ℝ) ≤ 4)
  have hq : 0 < q := lt_of_lt_of_le (by positivity) h
  rw [div_le_iff₀ hq]
  have h1 := w212931 hS 20
  unfold v918804
  calc m = 4 * m * S ^ 20 * (S⁻¹ ^ 20 / 4) := by linear_combination (-m) * h1
    _ ≤ q * (S⁻¹ ^ 20 / 4) := by gcongr
    _ = S⁻¹ ^ 20 / 4 * q := by ring

theorem w458546 {q' q S : ℝ} (hS : 0 < S) (hq' : 0 < q') (h : q' * S ^ 20 ≤ q) : q' / q ≤ v918804 S := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) h
  rw [div_le_iff₀ hq]
  have h1 := w212931 hS 20
  unfold v918804
  calc q' = q' * S ^ 20 * S⁻¹ ^ 20 := by rw [mul_assoc, mul_comm (S ^ 20), h1, mul_one]
    _ ≤ q * S⁻¹ ^ 20 := by gcongr
    _ = S⁻¹ ^ 20 * q := by ring

theorem w070487 {m q : ℕ} {S : ℝ} (hS : 100 ≤ S) (h : 4 * (m : ℝ) * S ^ 20 ≤ q) : m ≤ q := by
  have h1 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have : (m : ℝ) ≤ q := by nlinarith
  exact_mod_cast this

theorem w802669 {S t h : ℝ} (hS : 100 ≤ S) (ht₀ : 0 ≤ t) (ht : t ≤ S⁻¹ ^ 19) (hh₀ : 0 ≤ h) (hh : h ≤ S ^ 2) :
    2 * w001460 t h ≤ S⁻¹ ^ 6 := by
  have hS0 : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hS
  have w625383 : u * S = 1 := inv_mul_cancel₀ hS0.ne'
  have hr : t ^ ((3 : ℝ) / 4) ≤ u ^ 14 := by
    calc t ^ ((3 : ℝ) / 4) ≤ (u ^ 19) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow ht₀ ht (by norm_num)
      _ = u ^ ((19 : ℝ) * (3 / 4)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
      _ ≤ u ^ ((14 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num)
      _ = u ^ 14 := Real.rpow_natCast u 14
  have w125360 : t * h ≤ u ^ 17 := by
    calc t * h ≤ u ^ 19 * S ^ 2 := by gcongr
      _ = u ^ 17 * (u * S) ^ 2 := by ring
      _ = u ^ 17 := by rw [w625383]; ring
  have hsq : 3 * t ^ ((3 : ℝ) / 4) + t * h ≤ (u ^ 6 / 2) ^ 2 := by
    have h12 : 0 < u ^ 12 := by positivity
    have e1 : u ^ 14 = u ^ 12 * u ^ 2 := by ring
    have e2 : u ^ 17 = u ^ 12 * u ^ 5 := by ring
    have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    have w150750 : u ^ 5 ≤ 1 / 10000 := by
      have : u ^ 5 = u ^ 2 * u ^ 3 := by ring
      have : u ^ 3 ≤ 1 := pow_le_one₀ hu0.le (by linarith)
      nlinarith [pow_pos hu0 2]
    nlinarith
  have hk : w001460 t h ≤ u ^ 6 / 2 := by
    unfold w001460
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * h) ≤ Real.sqrt ((u ^ 6 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = u ^ 6 / 2 := Real.sqrt_sq (by positivity)
  linarith

theorem w595755 {S θ f : ℝ} (hS : 100 ≤ S) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ S) :
    S⁻¹ ^ 8 + (f + S⁻¹ ^ 4) + ((2 * θ + 2 * S) * S⁻¹ ^ 6 + 4 * S⁻¹ ^ 4) ≤ f + S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hS
  have w625383 : u * S = 1 := inv_mul_cancel₀ hS0.ne'
  have w911673 : (2 * θ + 2 * S) * u ^ 6 ≤ 4 * u ^ 5 := by
    calc (2 * θ + 2 * S) * u ^ 6 ≤ (4 * S) * u ^ 6 := by gcongr; linarith
      _ = 4 * u ^ 5 * (u * S) := by ring
      _ = 4 * u ^ 5 := by rw [w625383, mul_one]
  have h2 : 0 < u ^ 2 := by positivity
  have w734877 : u ^ 8 = u ^ 2 * u ^ 6 := by ring
  have w033666 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
  have w574061 : u ^ 5 = u ^ 2 * u ^ 3 := by ring
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 100 := by
    have : u ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have w911930 : u ^ 6 ≤ 1 / 100 := by
    have : u ^ 6 = u ^ 3 * u ^ 3 := by ring
    nlinarith [pow_pos hu0 3]
  nlinarith

theorem w883553 {S c : ℝ} (hS : 100 ≤ S) (hc₀ : 0 ≤ c) (hc : c ≤ S) : c * (v918804 S / 4) ≤ S⁻¹ ^ 19 := by
  have hS0 : 0 < S := by linarith
  have w625383 : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
  have hu0 : 0 < S⁻¹ := inv_pos.mpr hS0
  unfold v918804
  calc c * (S⁻¹ ^ 20 / 4) ≤ S * (S⁻¹ ^ 20 / 4) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = S⁻¹ ^ 19 * (S⁻¹ * S) / 4 := by ring
    _ ≤ S⁻¹ ^ 19 := by rw [w625383, mul_one]; linarith [pow_pos hu0 19]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem w523366 {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    w263960 ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · obtain ⟨hst, -⟩ := h1 P hP
    rintro (α | α) <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hst α
    · refine ⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => ?_⟩
      funext μ
      simp [hz i hi]
    · refine ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => ?_⟩
      funext μ
      simp [hz i hi]
  · obtain ⟨-, hb⟩ := h1 P hP
    rintro (α | α) i μ
    · exact (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans (hb α i μ)
    · exact (NNReal.coe_le_coe.mpr tsub_le_self).trans (hb α i μ)
  · rw [Fintype.card_sum]
    push_cast
    linarith

omit [Fintype σ] [DecidableEq σ] in
theorem w105884 {σ' : Type} [Fintype σ'] [DecidableEq σ'] {ω : v052466} {S : ℝ} {n : ℕ} {q : σ → ℕ}
    {q' : σ' → ℕ} (hq : w323743 ω S n q) (hq' : w323743 ω S n q') : w323743 ω S n (Sum.elim q q') := by
  rintro (α | α)
  · exact hq α
  · exact hq' α

end v265048
end w883580
