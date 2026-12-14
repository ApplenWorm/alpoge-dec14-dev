module

public import P.M80458
public import P.M23111

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w192360
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w170708 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q), E.w323743 m a q → w369767 X →
      w682062 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.w293067 a q X) := by
  refine ⟨44, fun E hE m q _ a X hF hX => ?_⟩
  obtain ⟨hcR, w637820, -⟩ := hE
  obtain ⟨hm1, hmn, w677183, w408410, w223311⟩ := hF
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos w857782
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) ≤ E.Z := le_trans zero_le_one w081952
  have hZT : E.Z ^ 12 ≤ E.sc.T := (pow_le_pow_right₀ w081952 (by norm_num)).trans w637820
  have w123776 : w733139 E.w E.sc E.w229224 E.B m a := ⟨hm1, hmn, E.g, E.w654594, E.w989337, w408410⟩
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.w982104
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hsq : Real.sqrt E.Z ≤ E.Z :=
    (Real.sqrt_le_sqrt (by nlinarith : E.Z ≤ E.Z ^ 2)).trans_eq (Real.sqrt_sq w019127)
  have w934531 : E.Z ^ 3 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hs : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg w404670.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg w019127 3) hs (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact hZT
  have hm : (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have w866059 : 0 ≤ (Fintype.card E.w.D : ℝ) * m := by positivity
    calc (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ (Fintype.card E.w.D : ℝ) * m * E.Z :=
          mul_le_mul_of_nonneg_left (E.w003863.trans hsq) w866059
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul hD w677183 (by positivity) w019127) le_rfl w019127 (mul_nonneg w019127 w019127)
      _ = E.Z ^ 3 := by ring
      _ ≤ E.sc.T ^ (1 / 4 : ℝ) := w934531
  obtain ⟨z', hz', hd⟩ := v476373.w389047 E.ℛ (le_trans (by norm_num) hcR) w123776 w223311 hX hm (le_trans (by norm_num) hcR)
  refine ⟨z', hz', hd.trans ?_⟩
  have he : E.sc.e ≤ (E.sc.T ^ 6)⁻¹ :=
    E.w654594.1.1.1.trans (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 (by omega)))
  have w439291 : E.sc.e * E.sc.T ^ 6 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_pos w404670 6).le
    rwa [inv_mul_cancel₀ (pow_ne_zero _ w404670.ne')] at h
  have h1 : E.sc.e * E.sc.T ^ 5 * 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.sc.T by linarith [E.sc.w487912])
      (mul_nonneg E.sc.w126749.le (pow_pos w404670 5).le)
    calc E.sc.e * E.sc.T ^ 5 * 2 ≤ E.sc.e * E.sc.T ^ 5 * E.sc.T := h
      _ = E.sc.e * E.sc.T ^ 6 := by ring
      _ ≤ 1 := w439291
  set u : ℝ := E.sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg w404670.le _
  have w265392 : u ^ 4 = E.sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w714070 : E.Z ^ 11 ≤ u := by
    rw [← pow_le_pow_iff_left₀ (pow_nonneg w019127 11) hu0 (by norm_num : (4 : ℕ) ≠ 0), w265392, ← pow_mul]
    exact w637820
  have hfac : (2 : ℝ) * (Nat.factorial 21 : ℝ) ≤ u :=
    le_trans (by norm_num [Nat.factorial]) ((pow_le_pow_left₀ (by norm_num) E.w472339 11).trans w714070)
  have h2 : 2 * u ^ 20 ≤ Real.exp u := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp u hu0 21)
    rw [le_div_iff₀ (by positivity)]
    calc 2 * u ^ 20 * (Nat.factorial 21 : ℝ) = (2 * (Nat.factorial 21 : ℝ)) * u ^ 20 := by ring
      _ ≤ u * u ^ 20 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = u ^ 21 := by ring
  have hx : Real.exp (-u) * E.sc.T ^ 5 * 2 ≤ 1 := by
    have w798747 : E.sc.T ^ 5 = u ^ 20 := by rw [← w265392]; ring
    rw [w798747, Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos u), mul_one]
    linarith
  rw [← one_div, le_div_iff₀ (pow_pos w404670 3)]
  linarith

end w920300.w192360

end
