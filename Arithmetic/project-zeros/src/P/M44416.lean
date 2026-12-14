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

theorem w535831 (c₀ c : ℕ) : ∃ c' : ℕ, ∀ c'' : ℕ, c' ≤ c'' → ∀ ce : ℕ, c₀ ≤ ce → 20 ≤ ce →
    ∀ (B x Θ : ℝ) (sc : w816080) (h η ε₁ : ℝ) (M : ℕ), w665743.w864537 ce c'' B x sc h → v274379 c'' Θ sc h η M →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    w648824.w841544 sc ∧ ∃ g : w566519, g.η = η ∧ g.K = ⌈Real.log ε₁⁻¹ / η⌉₊ + ⌈Real.log 2 / η⌉₊ ∧
      g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h ∧ w111917 c₀ sc g ∧ w386538 c sc g sc.T ∧
      (g.β * sc.T) ^ c ≤ sc.G ∧ sc.G ^ c ≤ sc.ω.Λ := by
  refine ⟨max (max c₀ c + 1) 2500, ?_⟩
  intro c'' w120835 ce w278894 w219738 B x Θ sc h η ε₁ M hS hSt hε0 w316566 w886349
  have hc1 : max c₀ c + 1 ≤ c'' := le_trans (le_max_left _ _) w120835
  have w009678 : 2500 ≤ c'' := le_trans (le_max_right _ _) w120835
  have hc0 : c₀ + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_left c₀ c) 1) hc1
  have hcc : c + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_right c₀ c) 1) hc1
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w318966 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have w048194 : ∀ k, k ≤ c'' → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ w650868 hk).trans hSt.pow_le
  have w155282 : 8 * Θ ≤ sc.T := by
    have := w048194 2 (by omega)
    nlinarith
  have w134156 : Θ ^ 2 + Θ + 2 ≤ sc.T := by
    have := w048194 3 (by omega)
    nlinarith [sq_nonneg Θ, mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)]
  have w706041 : (1 : ℝ) ≤ sc.T ^ c'' := one_le_pow₀ w857782
  have hh : sc.T ^ c'' ≤ h := hS.w712866
  have w420040 : (1 : ℝ) ≤ h := w706041.trans hh
  have w133326 : (0 : ℝ) < h := by linarith
  have hη := hSt.w910063
  have w198273 := hSt.eta
  have w141982 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have w185232 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w525212 : η ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    have := hSt.w536597
    norm_num at *
    linarith
  have w535232 : Real.exp η ≤ 2 := by
    calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr w525212
      _ = 2 := Real.exp_log (by norm_num)
  have w350050 : w648824.w841544 sc := by
    unfold w648824.w841544
    refine ⟨?_, ?_, ?_⟩
    · have e0 : (10 : ℝ) ^ 5000 = (10 ^ 2) ^ 2500 := pow_mul 10 2 2500
      have e1 : (10 : ℝ) ^ 2 = 100 := by norm_num
      rw [e0, e1]
      exact (pow_le_pow_left₀ (by norm_num) hΘ 2500).trans (w048194 _ w009678)
    · have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hSt.w370372
      have h2 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h3 : Θ ^ (1000 : ℕ) ≤ sc.T := w048194 1000 (by omega)
        calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul w423507]
              norm_num
          _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      linarith
    · have e1 : sc.T ^ (-20 : ℝ) = (sc.T ^ (20 : ℕ))⁻¹ := by
        rw [Real.rpow_neg w735590.le]
        norm_cast
      rw [e1, hS.w314360]
      exact inv_anti₀ (pow_pos w735590 _) (pow_le_pow_right₀ w857782 w219738)
  have w754179 : (10 : ℝ) ≤ ε₁⁻¹ := by
    rw [← one_div, le_div_iff₀ hε0]
    linarith
  have w880922 : 0 < ε₁⁻¹ := inv_pos.mpr hε0
  have w384215 : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg (by linarith)
  have w708888 : Real.log ε₁⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos w880922
    linarith
  set kl := ⌈Real.log ε₁⁻¹ / η⌉₊ with w794563
  set w202795 := ⌈Real.log 2 / η⌉₊ with w407437
  have w471911 : (kl : ℝ) < Real.log ε₁⁻¹ / η + 1 := Nat.ceil_lt_add_one (div_nonneg w384215 hη.le)
  have w057438 : (w202795 : ℝ) < Real.log 2 / η + 1 := Nat.ceil_lt_add_one (div_nonneg w185232.le hη.le)
  have w764847 : 0 ≤ (kl : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have w325636 : (kl : ℝ) * η ≤ Real.log ε₁⁻¹ + η := by
    have := mul_lt_mul_of_pos_right w471911 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have w908825 : (w202795 : ℝ) * η ≤ Real.log 2 + η := by
    have := mul_lt_mul_of_pos_right w057438 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have w652740 : Real.exp ((kl : ℝ) * η) ≤ 2 * Θ := by
    calc Real.exp ((kl : ℝ) * η) ≤ Real.exp (Real.log ε₁⁻¹ + η) := Real.exp_le_exp.mpr w325636
      _ = ε₁⁻¹ * Real.exp η := by rw [Real.exp_add, Real.exp_log w880922]
      _ ≤ Θ * 2 := mul_le_mul w886349 w535232 (Real.exp_pos _).le w423507
      _ = 2 * Θ := mul_comm _ _
  have w311572 : Real.exp ((w202795 : ℝ) * η) ≤ 4 := by
    calc Real.exp ((w202795 : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr w908825
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 4 := by linarith
  have w040200 : ((kl + w202795 : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    have a1 : Real.log ε₁⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul w708888 w198273 (inv_nonneg.mpr hη.le) w423507
    have a2 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul w141982.le w198273 (inv_nonneg.mpr hη.le) zero_le_one
        _ = Θ := one_mul _
    nlinarith
  have w491383 : Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ sc.T := by
    push_cast
    rw [add_mul, Real.exp_add]
    calc Real.exp ((kl : ℝ) * η) * Real.exp ((w202795 : ℝ) * η) ≤ (2 * Θ) * 4 :=
          mul_le_mul w652740 w311572 (Real.exp_pos _).le (by linarith)
      _ ≤ sc.T := by linarith
  have w326949 : h * Real.exp (-((kl : ℝ) * η)) * Real.exp ((kl : ℝ) * η) = h := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have w909999 : h * Real.exp (-((kl : ℝ) * η)) ≤ h :=
    mul_le_of_le_one_right w133326.le (Real.exp_le_one_iff.mpr (by linarith))
  have w814361 : 0 < h * Real.exp (-((kl : ℝ) * η)) := mul_pos w133326 (Real.exp_pos _)
  have w646872 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  obtain ⟨g, w312361, w486733, w333139⟩ : ∃ g : w566519, g.β = h * Real.exp (-((kl : ℝ) * η)) ∧ g.η = η ∧ g.K = kl + w202795 :=
    ⟨⟨h * Real.exp (-((kl : ℝ) * η)), η, kl + w202795, w814361, hη, by linarith [hSt.w536597]⟩, rfl, rfl, rfl⟩
  have w813904 : g.β * sc.T ≤ h * sc.T := by
    rw [w312361]
    exact mul_le_mul_of_nonneg_right w909999 w735590.le
  have w300150 : 0 ≤ g.β * sc.T := by
    rw [w312361]
    exact mul_nonneg w814361.le w735590.le
  have w262104 : ∀ a : ℕ, a + 1 ≤ c'' → w386538 a sc g sc.T := by
    intro a ha
    unfold w386538
    refine ⟨?_, ?_, ?_, ?_, ?_, hS.w537392, ?_, hS.w272391⟩
    · rw [w333139]
      exact w040200
    · rw [w333139, w486733]
      exact w491383
    · have e1 : sc.T ^ a * sc.T ≤ h := by
        rw [← pow_succ]
        exact (pow_le_pow_right₀ w857782 ha).trans hh
      have e2 : sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ g.β * Real.exp ((kl : ℝ) * η) := by
        rw [w312361, w326949]
        calc sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ sc.T ^ a * sc.T :=
              mul_le_mul_of_nonneg_left (w652740.trans (by linarith)) (pow_pos w735590 a).le
          _ ≤ h := e1
      exact le_of_mul_le_mul_right e2 (Real.exp_pos _)
    · exact (pow_le_pow_left₀ w300150 w813904 a).trans ((pow_le_pow_right₀ w646872 (by omega)).trans hS.w406919)
    · exact (pow_le_pow_left₀ w300150 w813904 a).trans ((pow_le_pow_right₀ w646872 (by omega)).trans hS.w659948)
    · intro P hP
      obtain ⟨p1, p2⟩ := hS.thin P hP
      refine ⟨p1, p2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
      have : (sc.T ^ c'')⁻¹ ≤ (sc.T ^ a)⁻¹ :=
        inv_anti₀ (pow_pos w735590 _) (pow_le_pow_right₀ w857782 (by omega))
      linarith
  refine ⟨w350050, g, w486733, w333139, ?_, ?_, w262104 c hcc, ?_, ?_⟩
  · rw [w312361]
    exact w326949
  · unfold w111917
    refine ⟨⟨?_, ?_⟩, w262104 c₀ hc0⟩
    · rw [hS.w314360]
      exact inv_anti₀ (pow_pos w735590 _) (pow_le_pow_right₀ w857782 w278894)
    · rw [w312361, mul_inv, Real.exp_neg, inv_inv]
      calc h⁻¹ * Real.exp ((kl : ℝ) * η) ≤ h⁻¹ * sc.T :=
            mul_le_mul_of_nonneg_left (w652740.trans (by linarith)) (inv_nonneg.mpr w133326.le)
        _ = sc.T * h⁻¹ := mul_comm _ _
        _ ≤ sc.τ := hS.w849148
  · exact (pow_le_pow_left₀ w300150 w813904 c).trans ((pow_le_pow_right₀ w646872 (by omega)).trans hS.w919198)
  · have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
    exact (pow_le_pow_right₀ w417284 (by omega)).trans hS.w445622

end w920300.v599355.w952985
