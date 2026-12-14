module
public import P.M51188
public import P.M06661
public import P.M52190
public import P.M07908
public import P.M71805
public import P.M32319

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w502244
open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private theorem w639304 {ce c : ℕ} {B x : ℝ} {sc : w816080} {h η : ℝ} (hS : w920300.w665743.w864537 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    (w532320 : Real.exp (-(k₀ * η)) ≤ sc.T) (w578897 : Real.exp (k₁ * η) ≤ sc.T) (hK : ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T)
    (w491383 : Real.exp ((k₁ - k₀) * η) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    w386538 c' sc (w763012.w827927 hh hη w018422 k₀ k₁) sc.T ∧
      ((w763012.w827927 hh hη w018422 k₀ k₁).β * sc.T) ^ c' ≤ sc.G := by
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  have hβ : (w763012.w827927 hh hη w018422 k₀ k₁).β = h * Real.exp (k₀ * η) := rfl
  have w646872 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hS.w712866
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w646872 w857782
  have hp := Real.exp_pos (k₀ * η)
  have w661177 : h * Real.exp (k₀ * η) * sc.T ≤ (h * sc.T) ^ 2 := by
    have e1 : Real.exp (k₀ * η) ≤ Real.exp (k₁ * η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le)
    have e2 : h * Real.exp (k₀ * η) ≤ h * sc.T := mul_le_mul_of_nonneg_left (e1.trans w578897) hh.le
    calc h * Real.exp (k₀ * η) * sc.T ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_right e2 w404670.le
      _ ≤ h * sc.T * (h * sc.T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left w404670.le w646872) (by positivity)
      _ = (h * sc.T) ^ 2 := by ring
  have w691213 : h ≤ h * Real.exp (k₀ * η) * sc.T := by
    have e1 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
      rw [Real.exp_neg] at w532320
      have := mul_le_mul_of_nonneg_left w532320 hp.le
      rwa [mul_inv_cancel₀ hp.ne'] at this
    nlinarith
  have w814361 : 0 ≤ h * Real.exp (k₀ * η) * sc.T := by positivity
  have w462571 : (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ (h * sc.T) ^ c := by
    calc (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ ((h * sc.T) ^ 2) ^ c' := pow_le_pow_left₀ w814361 w661177 c'
      _ = (h * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w306346 (by omega)
  have hcc : c' ≤ c := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.w537392, ?_, hS.w272391⟩, ?_⟩
  · show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact_mod_cast hK
  · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact w491383
  · rw [hβ]
    have e1 : sc.T ^ c' * sc.T ≤ h * Real.exp (k₀ * η) * sc.T := by
      calc sc.T ^ c' * sc.T = sc.T ^ (c' + 1) := by ring
        _ ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
        _ ≤ h := hS.w712866
        _ ≤ _ := w691213
    exact le_of_mul_le_mul_right e1 w404670
  · rw [hβ]
    exact w462571.trans hS.w406919
  · rw [hβ]
    exact w462571.trans hS.w659948
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hcc)
    gcongr
  · rw [hβ]
    exact w462571.trans hS.w919198

theorem w746093 (hH : w416668) : ∃ w833587 : ℕ, ∀ ce : ℕ, w833587 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (q₀ : ℕ) (lo U : ℝ),
    w920300.w665743.w864537 ce c B x sc h → w648824.w841544 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    q₀.Prime → (q₀ : ℝ) ≤ sc.T → Real.exp ((k₁ - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    w332475 w sc h η m k₀ k₁ lo U (m * Real.log q₀ + cS * Real.log sc.T) := by
  obtain ⟨w591178, hC⟩ := w920300.v476208.w991620 hH
  refine ⟨w591178, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := w763012.w244194 hH ce
  refine ⟨2 * (cF + w591178) + 2, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ q₀ lo U hS w889606 hη w018422 hk hq₀ w474728 w354342 w532320 hτ w578897 hK hm hlo hU
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos w404670 c) hS.w712866
  have w533376 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  have w491383 : Real.exp ((k₁ - k₀) * η) ≤ sc.T := by
    have e1 : (q₀ : ℝ) * (1 - 1 / sc.T) ≤ q₀ := by
      have : 0 ≤ 1 / sc.T := by positivity
      nlinarith
    linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  obtain ⟨w143720, w927910⟩ := w639304 hS hh hη w018422 hk w532320 w578897 hK w491383 (c' := cF) (by omega)
  obtain ⟨w506240, w094850⟩ := w639304 hS hh hη w018422 hk w532320 w578897 hK w491383 (c' := w591178) (by omega)
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w646872 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hS.w712866
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w646872 w857782
  obtain ⟨w682678, w895930⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have w726002 : sc.lo ≤ sc.Y := ((sc.w694196 w682678 w895930).1).trans (sc.w694196 w682678 w895930).2
  have w206306 : (h * sc.T) ^ c ≤ sc.lo := hS.w406919
  have w722820 : 1 ≤ sc.Y := ((one_le_pow₀ w306346).trans w206306).trans w726002
  have w597482 : 0 < sc.Y := by linarith
  intro P hP
  obtain ⟨hst, w399561, w408410, w054873⟩ := w763012.w489515 P hP hh hη w018422
  have w304839 : w849085 sc.n (P.w321324 h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ w328297 w127002 => ?_, fun q _ hqz w908310 => ?_⟩
  · have w307765 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    have w538395 : sc.Y ^ (sc.n + 2) ≤ Q := by
      rw [← Real.exp_log (pow_pos w597482 _), ← Real.exp_log w307765]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_pow]
      push_cast at hlo ⊢
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (cF + w591178) + 2) w154330]
    have w813904 : ((w763012.w827927 hh hη w018422 k₀ k₁).β * sc.T) ^ cF ≤ sc.Y ^ 2 := by
      obtain ⟨-, -, -, w644467, -⟩ := w143720
      have e1 : ((w763012.w827927 hh hη w018422 k₀ k₁).β * sc.T) ^ cF ≤ sc.lo := w644467
      nlinarith
    refine hF w sc _ w143720 w927910 hS.w314360 hτ (P.w321324 h η) Q w304839 w408410 w399561 ?_ (by linarith)
    calc sc.Y ^ sc.n * ((w763012.w827927 hh hη w018422 k₀ k₁).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ 2 := mul_le_mul_of_nonneg_left w813904 (by positivity)
      _ = sc.Y ^ (sc.n + 2) := by ring
      _ ≤ Q := w538395
  · have w190203 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    refine hC w sc _ ⟨⟨?_, hτ⟩, w506240⟩ w094850 q₀ hq₀ w474728 0 (w763012.w827927 hh hη w018422 k₀ k₁).K
      (by simp) ?_ (P.w321324 h η) m hm hst w399561 w408410 w054873 q ?_ (by linarith)
    · rw [hS.w314360]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hce)
    · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ _
      rw [hKc]
      exact w354342
    · have w639283 : (0 : ℝ) < q₀ := by linarith
      rw [← Real.exp_log (by positivity  : (0 : ℝ) < (q₀ : ℝ) ^ m * sc.T ^ w591178), ← Real.exp_log w190203]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by positivity)   (by positivity), Real.log_pow, Real.log_pow]
      push_cast at hqz ⊢
      have : (w591178 : ℝ) ≤ 2 * (cF + w591178) + 2 := by
        have : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
        linarith
      nlinarith

theorem w918270 (hH : w416668) : ∃ w833587 : ℕ, ∀ ce : ℕ, w833587 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U : ℝ),
    w920300.w665743.w864537 ce c B x sc h → w648824.w841544 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    Real.exp ((k₁ - k₀) * η) ≤ 4 →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    w332475 w sc h η m k₀ k₁ lo U (m * Real.log 5 + cS * Real.log sc.T) := by
  obtain ⟨w833587, h1⟩ := w746093 hH
  refine ⟨w833587, fun ce hce => ?_⟩
  obtain ⟨cS, h2⟩ := h1 ce hce
  refine ⟨cS, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ lo U hS w889606 hη w018422 hk w354342 w532320 hτ w578897 hK hm hlo hU
  have hT := sc.w487912
  have h5 : Real.exp ((k₁ - k₀) * η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have e1 : 1 / sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    push_cast
    nlinarith
  have := h2 c hc B x w sc h η m k₀ k₁ 5 lo U hS w889606 hη w018422 hk (by norm_num)
    (by push_cast; linarith) h5 w532320 hτ w578897 hK hm hlo hU
  simpa using this

end w920300.w502244
