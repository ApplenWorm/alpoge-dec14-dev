module
public import P.M91130
public import P.M88318
public import P.M27595

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w919776.w206736

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter w920300.Base

theorem w091508 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ cS c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ),
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ P : w189047, P.v364617 m (-(kl : ℤ)) w202795 →
      (∀ (Q : ℕ) [NeZero Q], ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ Real.log Q →
        Real.log Q ≤ sc.T / 4 → Nonempty (w.w514595 sc Q (P.w321324 h η))) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : w551197 w sc q (P.w321324 h η), w464626 ζ := by
  obtain ⟨w833587, hce⟩ := w920300.w502244.w746093 hH
  refine ⟨w833587, fun ce w494006 => ?_⟩
  obtain ⟨cS, w234599⟩ := hce ce w494006
  refine ⟨cS, max cS 3, fun C c hc B x w sc h η ε Θ m κ kl w202795 N R hS P hP => ?_⟩
  have w256910 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have hη := hS.hη
  have w018422 := hS.w018422
  have hε := hS.ε_pos
  have hε' := hS.w421817
  have hΘ := hS.w076532
  have w886349 := hS.w973488
  have w289208 := hS.w047749
  have w671688 : Θ ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) hc3) hS.w817031
  have w134156 : Θ ^ 3 = Θ * Θ * Θ := by ring
  have w963039 : 100 * Θ ≤ Θ * Θ := by nlinarith
  have w741099 : 100 * (Θ * Θ) ≤ Θ * Θ * Θ := by nlinarith
  have w879478 : 100 ≤ sc.T := by nlinarith
  have w404670 : 0 < sc.T := by linarith
  have w513758 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
  have w384215 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have w708888 : Real.log ε⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    linarith
  have w203211 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w496136 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have w124301 : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have w487756 : Real.exp (2 * η) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have w747518 : Real.exp (2 * η) < 2.7182818286 := by
    have := Real.exp_one_lt_d9
    linarith
  have w407437 : (w202795 : ℝ) * η < Real.log 2 + η := by
    have h1 : (w202795 : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.w510850]
      exact Nat.ceil_lt_add_one (div_nonneg w496136 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have w794563 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.w875444]
      exact Nat.ceil_lt_add_one (div_nonneg w384215 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have w074030 : (w202795 : ℝ) ≤ Θ + 1 := by
    have h1 : (w202795 : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.w510850]
      exact Nat.ceil_lt_add_one (div_nonneg w496136 hη.le)
    have h2 : Real.log 2 / η ≤ 1 * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul w203211.le w289208 (inv_nonneg.mpr hη.le) (by norm_num)
    linarith
  have w067210 : (kl : ℝ) ≤ Θ * Θ + 1 := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.w875444]
      exact Nat.ceil_lt_add_one (div_nonneg w384215 hη.le)
    have h2 : Real.log ε⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul w708888 w289208 (inv_nonneg.mpr hη.le) (by linarith)
    linarith
  have w143865 : ⌊8 / ε⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by rw [le_div_iff₀ hε]; linarith)).ne'
  obtain ⟨q₀, w244112, w820910, w391107⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊8 / ε⌋₊ w143865
  have w836949 : 8 * ε⁻¹ ≤ (q₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (8 / ε)
    have h2 : ((⌊8 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast w820910
    have h3 : (8 : ℝ) / ε = 8 * ε⁻¹ := div_eq_mul_inv _ _
    linarith
  have w807365 : (q₀ : ℝ) ≤ 16 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * ((⌊8 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast w391107
    have h2 := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hε.le)
    have h3 : (16 : ℝ) / ε = 2 * (8 / ε) := by ring
    linarith
  have w327392 : (q₀ : ℝ) ≤ sc.T := by
    have h3 : (16 : ℝ) / ε = 16 * ε⁻¹ := by ring
    nlinarith
  have hSup := w234599 c w256910 B x w sc h η m (-(kl : ℤ)) (w202795 : ℤ) q₀
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hS.w370779 hS.w350050 hη w018422
    (by omega) w244112 w327392
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + Real.log ε⁻¹ + 2 * η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (inv_pos.mpr hε)]
        have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w879478
        have h2 : 8 * ε⁻¹ * (99 / 100) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
          mul_le_mul w836949 (by linarith) (by norm_num) (by positivity)
        have h3 : 2 * ε⁻¹ * Real.exp (2 * η) ≤ 2 * ε⁻¹ * 2.7182818286 :=
          mul_le_mul_of_nonneg_left w747518.le (by positivity)
        nlinarith)
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log ε⁻¹ + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε)]
        have h1 : ε⁻¹ * Real.exp η ≤ Θ * 3 :=
          mul_le_mul w886349 (by linarith) (Real.exp_pos _).le (by linarith)
        nlinarith)
    (by
      have hβ := hS.w437426
      simp only [w539914] at hβ
      convert hβ using 3 <;> (push_cast; ring))
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (by norm_num)]
        nlinarith)
    (by
      push_cast
      nlinarith)
    hS.w206267 le_rfl le_rfl
  obtain ⟨w365556, hcell⟩ := hSup P hP
  refine ⟨fun Q w307765 w146387 w376242 => @w365556 Q w307765 w146387 w376242, fun q w190203 w094685 w423175 => @hcell q w190203 ?_ w423175⟩
  have w306891 : (0 : ℝ) < 16 / ε := div_pos (by norm_num) hε
  have hpos : 0 < (16 / ε) ^ m * sc.T ^ cS := mul_pos (pow_pos w306891 m) (pow_pos w404670 cS)
  have h1 := Real.log_le_log hpos w094685
  rw [Real.log_mul (pow_pos w306891 m).ne' (pow_pos w404670 cS).ne', Real.log_pow, Real.log_pow] at h1
  have w975906 : (0 : ℝ) < q₀ := by exact_mod_cast w244112.pos
  have hlq := Real.log_le_log w975906 w807365
  have h2 : (m : ℝ) * Real.log q₀ ≤ m * Real.log (16 / ε) := mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
  linarith

end w920300.Base.w919776.w206736
