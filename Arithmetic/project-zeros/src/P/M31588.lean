module

public import P.M98452

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w874615.w298759
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}

theorem w031229 {m : ℕ} {a : w354910 L} (ha : w733139 w sc c B m a) (hS : sc.ω.S.Nonempty) :
    w850857 m a ≤ sc.T ^ 2 / 4 := by
  obtain ⟨-, hmn, g, hR, -, w408410⟩ := ha
  obtain ⟨⟨-, ⟨-, w354342, -⟩⟩, -, -, w916902⟩ := hR
  have hβ := g.w751549
  have hη := g.w890138
  have hT := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set w272072 : ℝ := (g.K : ℝ) * g.η with w491383
  have w804651 : 0 ≤ w272072 := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hle : g.β ≤ g.β * Real.exp w272072 := le_mul_of_one_le_right hβ.le (Real.one_le_exp w804651)
  have key : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ ≤ w272072 := by
    intro τ k
    have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp w272072)).indicator fun μ => μ⁻¹)
        (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β (g.β * Real.exp w272072)) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp w272072)).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (a τ k μ).2 (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a τ k μ = 0
            · simp only [h, NNReal.coe_zero, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hβ.trans hx.1).le) μ
            · have hmem : ∃ i < g.K, μ ∈ g.w158275 i := by
                by_contra hno
                simp only [not_exists, not_and] at hno
                exact h ((w408410 τ).2.1.2 k μ hno)
              obtain ⟨i, w838541, hi⟩ := hmem
              have w660186 : μ ∈ Set.Ioc g.β (g.β * Real.exp w272072) := by
                refine ⟨lt_of_le_of_lt ?_ hi.1, hi.2.trans ?_⟩
                · exact le_mul_of_one_le_right hβ.le
                    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
                · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
                  have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast w838541
                  exact mul_le_mul_of_nonneg_right this hη.le
              rw [Set.indicator_of_mem w660186]
              have hμ0 : (0 : ℝ) < μ := hμ
              have w350689 : (a τ k μ : ℝ) ≤ 1 := by exact_mod_cast (w408410 τ).2.2 k μ
              dsimp only
              rw [div_eq_mul_inv]
              calc (a τ k μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := one_mul _
      _ = w272072 := by
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hβ.le)),
            ← intervalIntegral.integral_of_le hle,
            integral_inv_of_pos hβ (mul_pos hβ (Real.exp_pos _)),
            mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have w903276 : w272072 ≤ Real.log sc.T := by
    calc w272072 = Real.log (Real.exp w272072) := (Real.log_exp _).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos _) w354342
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have w459353 : (m : ℝ) ≤ sc.T := by
    obtain ⟨P, hP⟩ := hS
    have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.w899016 P hP
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have w146394 : 1 ≤ Real.log sc.Y := by
      have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos _) he
    have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (m : ℝ) ≤ sc.n := hmn'
      _ ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_right w143865 w146394
      _ ≤ sc.T := sc.w746105
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.v462080, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w008945 : 64 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have w099620 : d ^ 10 ≤ sc.T := (pow_le_pow_left₀ (by linarith) hdc 10).trans w916902
    rcases Nat.lt_or_ge (Fintype.card w.D) 2 with h2 | h2
    · have : Fintype.card w.D = 1 := by have := w.v304463; omega
      rw [hd, this]
      norm_num
      linarith
    · have h2' : (2 : ℝ) ≤ d := by rw [hd]; exact_mod_cast h2
      have w376869 : (256 : ℝ) ≤ d ^ 8 := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ d ^ 8 := pow_le_pow_left₀ (by norm_num) h2' 8
      have : 64 * d ^ 2 ≤ d ^ 10 := by
        have w469865 : 0 ≤ d ^ 2 := sq_nonneg d
        calc 64 * d ^ 2 ≤ d ^ 8 * d ^ 2 := by nlinarith
          _ = d ^ 10 := by ring
      linarith
  have w113289 : 4 * (Fintype.card w.D : ℝ) * Real.log sc.T ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have hs0 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 w404670
    have w463900 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos hs0
      rw [Real.log_sqrt w404670.le] at h1
      linarith
    have w376869 : 8 * d ≤ Real.sqrt sc.T := by
      have := Real.sqrt_le_sqrt w008945
      rwa [show 64 * d ^ 2 = (8 * d) ^ 2 by ring, Real.sqrt_sq (by linarith)] at this
    have hss : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt w404670.le
    calc 4 * d * Real.log sc.T ≤ 4 * d * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left w463900 (by linarith)
      _ = (8 * d) * Real.sqrt sc.T := by ring
      _ ≤ Real.sqrt sc.T * Real.sqrt sc.T := mul_le_mul_of_nonneg_right w376869 hs0.le
      _ = sc.T := hss
  have w532384 : ∀ τ, w604244 m (a τ) ≤ sc.T * Real.log sc.T := by
    intro τ
    unfold w604244
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, Real.log sc.T :=
          Finset.sum_le_sum fun k _ => (key τ k).trans w903276
      _ = m * Real.log sc.T := by simp
      _ ≤ sc.T * Real.log sc.T := mul_le_mul_of_nonneg_right w459353 w565757
  unfold w850857
  calc ∑ τ, w604244 m (a τ) ≤ ∑ w354584 : L ≃ₐ[ℚ] L, sc.T * Real.log sc.T :=
        Finset.sum_le_sum fun τ _ => w532384 τ
    _ = (Fintype.card w.D : ℝ) * (sc.T * Real.log sc.T) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    _ ≤ sc.T ^ 2 / 4 := by nlinarith

end w920300.v476373.w874615.w298759
