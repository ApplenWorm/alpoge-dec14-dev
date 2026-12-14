module
public import P.M58629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w407366

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w962237 {f : ℝ → ℝ} {lo hi c : ℝ} (hlo : 0 < lo)
    (h0 : ∀ μ, 0 < μ → 0 ≤ f μ) (hf : ∀ μ, 0 < μ → f μ ≤ (Set.Icc lo hi).indicator (fun _ => c) μ) :
    ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ c * max (hi - lo) 0 := by
  have hint : Integrable ((Set.Icc lo hi).indicator (fun _ : ℝ => c)) (volume.restrict (Set.Ioi 0)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((continuous_const.integrableOn_Icc (μ := volume)).mono subset_rfl Measure.restrict_le_self)
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun _ => c) μ :=
        integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => h0 μ hμ) hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => hf μ hμ)
    _ = c * max (hi - lo) 0 := by
        rw [setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_right.2 (show Set.Icc lo hi ⊆ Set.Ioi 0 from fun μ hμ => lt_of_lt_of_le hlo hμ.1), setIntegral_const, Real.volume_real_Icc,
          smul_eq_mul, mul_comm]

theorem w080300 (a : ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ μ, a μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (w950397 : hi ≤ 19 / 10 * lo) (hle : ∀ μ, a μ ≤ 1) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) * a μ / μ ≤ 1 := by
  have h := w962237 (f := fun μ => (a μ : ℝ) * a μ / μ) (lo := lo) (hi := hi) (c := 1 / lo) hlo
    (fun μ hμ => div_nonneg (by positivity) hμ.le) (fun μ hμ => by
      by_cases ha : a μ = 0
      · rw [ha]
        simp only [NNReal.coe_zero, zero_mul, zero_div]
        exact Set.indicator_nonneg (fun _ _ => (one_div_pos.2 hlo).le) _
      · obtain ⟨h1, h2⟩ := hsupp μ ha
        rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨h1, h2⟩)]
        have w350689 : (a μ : ℝ) ≤ 1 := by exact_mod_cast hle μ
        have ha0 : (0 : ℝ) ≤ a μ := (a μ).2
        calc (a μ : ℝ) * a μ / μ ≤ 1 / μ := by
              rw [div_le_div_iff_of_pos_right hμ]
              nlinarith
          _ ≤ 1 / lo := one_div_le_one_div_of_le hlo h1)
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) * a μ / μ ≤ 1 / lo * max (hi - lo) 0 := h
    _ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hlo]
      exact max_le (by linarith) hlo.le

theorem w557361 (a : ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hsupp : ∀ μ, a μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hle : ∀ μ, a μ ≤ 1) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) ≤ hi := by
  have h := w962237 (f := fun μ => (a μ : ℝ)) (lo := lo) (hi := hi) (c := 1) hlo
    (fun μ _ => (a μ).2) (fun μ _ => by
      by_cases ha : a μ = 0
      · rw [ha, NNReal.coe_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hsupp μ ha)]
        exact_mod_cast hle μ)
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) ≤ 1 * max (hi - lo) 0 := h
    _ ≤ hi := by
      rw [one_mul]
      exact max_le (by linarith) hhi

variable {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)

theorem w652298 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo)
    (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (w950397 : hi ≤ 19 / 10 * lo) (hle : ∀ α j μ, st α j μ ≤ 1) :
    0 ≤ w249205 n st ∧ w249205 n st ≤ Fintype.card σ * n := by
  unfold w249205 w081091
  constructor
  · exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ =>
      setIntegral_nonneg measurableSet_Ioi fun μ hμ => div_nonneg (by positivity) (le_of_lt hμ)
  · calc ∑ α, ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α m μ : ℝ) * st α m μ / μ
        ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ =>
            w080300 (st α m) hlo (hsupp α m) w950397 (hle α m)
      _ = Fintype.card σ * n := by simp

theorem w218912 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hle : ∀ α j μ, st α j μ ≤ 1) :
    -(Fintype.card σ * n * hi) ≤ w216725 e n st := by
  unfold w216725
  have hD0 : ∀ α, 0 ≤ w942090 n (st α) := fun α => Finset.sum_nonneg fun m _ =>
    setIntegral_nonneg measurableSet_Ioi fun μ _ => (st α m μ).2
  have hD1 : ∀ α, w942090 n (st α) ≤ n * hi := fun α => by
    unfold w942090
    calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α m μ : ℝ)
        ≤ ∑ _m ∈ Finset.range n, hi :=
          Finset.sum_le_sum fun m _ => w557361 (st α m) hlo hhi (hsupp α m) (hle α m)
      _ = n * hi := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (by omega : Fintype.card Pl ≤ Fintype.card σ)
  have w240097 : 0 ≤ (n : ℝ) * hi := mul_nonneg n.cast_nonneg hhi
  have hsum : ∑ w423293 : Pl, -((n : ℝ) * hi) = -(Fintype.card Pl * ((n : ℝ) * hi)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc -(Fintype.card σ * n * hi) ≤ ∑ w423293 : Pl, -((n : ℝ) * hi) := by
        rw [hsum]
        nlinarith [mul_le_mul_of_nonneg_right hcard w240097]
    _ ≤ ∑ π, (w942090 n (st (e.up π)) - w942090 n (st (e.lo π))) :=
        Finset.sum_le_sum fun π _ => by linarith [hD0 (e.up π), hD1 (e.lo π)]

theorem w720303 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    0 ≤ w750798 e n st ∧ 0 ≤ w849750 e n st ∧ ∑ α, w604244 n (st α) = w750798 e n st + w849750 e n st := by
  have hM : ∀ α, 0 ≤ w604244 n (st α) := fun α => Finset.sum_nonneg fun m _ =>
    setIntegral_nonneg measurableSet_Ioi fun μ hμ => div_nonneg (st α m μ).2 (le_of_lt hμ)
  refine ⟨Finset.sum_nonneg fun π _ => hM _,
    add_nonneg (Finset.sum_nonneg fun π _ => hM _) (Finset.sum_nonneg fun i _ => hM _), ?_⟩
  unfold w750798 w849750 w561867.up w561867.lo
  rw [← e.sum_comp (fun α => w604244 n (st α)), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  ring

theorem w935338 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) (h0 : ∀ α j μ, st α j μ = 0) :
    w249205 n st = 0 ∧ w216725 e n st = 0 ∧ w750798 e n st = 0 ∧ w849750 e n st = 0 := by
  simp [w249205, w081091, w216725, w942090, w750798, w849750, w604244, h0]

end w920300.v307400.w407366

