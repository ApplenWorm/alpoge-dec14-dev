import P.M40020

noncomputable section

open Filter Topology Metric Set Polynomial

namespace w439130.w705092.Order

private def w164954 (Q : ℂ[X]) (N : ℂ → ℝ) (m : ℕ) (T : Finset ℂ) (t : ℂ) : ℝ :=
  N t ^ 2 * ‖Q.eval t‖ ^ (m + 1) / ∏ β ∈ T, ‖t - β‖

private lemma w974644 {Q : ℂ[X]} {N : ℂ → ℝ} {m k : ℕ} {C : ℝ} (T : Finset ℂ)
    (w738607 : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k) (t : ℂ) :
    w164954 Q N m T t ≤ ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖ := by
  unfold w164954
  have hP : 0 ≤ ∏ β ∈ T, ‖t - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  by_cases w717004 : Q.eval t = 0
  · simp [w717004]
  · refine div_le_div_of_nonneg_right ?_ hP
    calc N t ^ 2 * ‖Q.eval t‖ ^ (m + 1) = ‖Q.eval t‖ * (‖Q.eval t‖ ^ m * N t ^ 2) := by ring
      _ ≤ ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left (w738607 t w717004) (norm_nonneg _)

private lemma w349072 (Q : ℂ[X]) (C : ℝ) (k : ℕ) (T : Finset ℂ)
    (hT : Q.natDegree + 2 * k < T.card) :
    Tendsto (fun t => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖) (cocompact ℂ) (𝓝 0) := by
  set d := Q.natDegree
  set a := ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖
  set R := 1 + 2 * ∑ β ∈ T, ‖β‖
  set K := a * |C| * 2 ^ k * 2 ^ T.card
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := by
    have : 0 ≤ ∑ β ∈ T, ‖β‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have w657095 : ∀ᶠ t in cocompact ℂ, R ≤ ‖t‖ := tendsto_norm_cocompact_atTop.eventually_ge_atTop R
  refine squeeze_zero_norm' (a := fun t => K / ‖t‖) ?_ (tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop)
  filter_upwards [w657095] with t ht
  have h1 : 1 ≤ ‖t‖ := hR.trans ht
  have w846707 : 0 < ‖t‖ := zero_lt_one.trans_le h1
  have hQ : ‖Q.eval t‖ ≤ a * ‖t‖ ^ d := by
    rw [eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range (d + 1), Q.coeff i * t ^ i‖
        ≤ ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i * t ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖ * ‖t‖ ^ i := by simp [norm_pow]
      _ ≤ ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖ * ‖t‖ ^ d :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
      _ = a * ‖t‖ ^ d := by rw [Finset.sum_mul]
  have hk : (1 + ‖t‖ ^ 2) ^ k ≤ 2 ^ k * ‖t‖ ^ (2 * k) := by
    have : 1 + ‖t‖ ^ 2 ≤ 2 * ‖t‖ ^ 2 := by nlinarith
    calc (1 + ‖t‖ ^ 2) ^ k ≤ (2 * ‖t‖ ^ 2) ^ k := pow_le_pow_left₀ (by positivity) this k
      _ = 2 ^ k * ‖t‖ ^ (2 * k) := by rw [mul_pow, pow_mul]
  have hP : (‖t‖ / 2) ^ T.card ≤ ∏ β ∈ T, ‖t - β‖ := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β hβ => ?_
    have w668084 : 2 * ‖β‖ ≤ R - 1 := by
      have := Finset.single_le_sum (f := fun β : ℂ => ‖β‖) (fun _ _ => norm_nonneg _) hβ
      simp only [R]
      linarith
    have := norm_sub_norm_le t β
    linarith
  have w094430 : 0 < (‖t‖ / 2) ^ T.card := by positivity
  have w728137 : 0 ≤ ∏ β ∈ T, ‖t - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hnorm : ‖‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖‖
      = ‖Q.eval t‖ * (|C| * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖ := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_norm, abs_of_nonneg w728137,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖t‖ ^ 2) ^ k)]
  rw [hnorm]
  calc ‖Q.eval t‖ * (|C| * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖
      ≤ (a * ‖t‖ ^ d) * (|C| * (2 ^ k * ‖t‖ ^ (2 * k))) / (‖t‖ / 2) ^ T.card :=
        div_le_div₀ (by positivity)
          (mul_le_mul hQ (mul_le_mul_of_nonneg_left hk (abs_nonneg C)) (by positivity) (by positivity))
          w094430 hP
    _ ≤ K / ‖t‖ := by
        rw [div_le_div_iff₀ w094430 w846707]
        calc a * ‖t‖ ^ d * (|C| * (2 ^ k * ‖t‖ ^ (2 * k))) * ‖t‖
            = (a * |C| * 2 ^ k) * ‖t‖ ^ (d + 2 * k + 1) := by ring
          _ ≤ (a * |C| * 2 ^ k) * ‖t‖ ^ T.card :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hT) (by positivity)
          _ = K * (‖t‖ / 2) ^ T.card := by
            rw [div_pow]
            field_simp
            ring

private lemma w151242 {Q : ℂ[X]} {N : ℂ → ℝ} {m k : ℕ} {C : ℝ} {T : Finset ℂ}
    (hcont : ContinuousOn N {t | Q.eval t ≠ 0}) (w201631 : ∀ t, Q.eval t ≠ 0 → 0 ≤ N t)
    (w738607 : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k)
    (hT : ∀ β ∈ T, Q.eval β ≠ 0 ∧ ∃ M, ∀ᶠ w in 𝓝 β, N w ≤ M * ‖w - β‖) :
    Continuous (w164954 Q N m T) := by
  classical
  have w894379 : Continuous fun t => Q.eval t := Q.continuous
  have w728137 : ∀ S : Finset ℂ, Continuous fun t : ℂ => ∏ β ∈ S, ‖t - β‖ := fun S =>
    continuous_finsetProd _ fun β _ => (continuous_id.sub continuous_const).norm
  have hF0 : ∀ t, 0 ≤ w164954 Q N m T t := fun t => by
    unfold w164954
    exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  by_cases w686030 : Q.eval t₀ = 0
  ·
    have ht₀ : t₀ ∉ T := fun h => (hT t₀ h).1 w686030
    have hP : ∏ β ∈ T, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => ht₀ (h ▸ hβ))
    have w107972 : w164954 Q N m T t₀ = 0 := by simp [w164954, w686030]
    have hB : Tendsto (fun t => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖) (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous fun t : ℂ => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) := by fun_prop
      have := hc.continuousAt.div (w728137 T).continuousAt hP
      simpa [Pi.div_def, w686030] using this.tendsto
    rw [ContinuousAt, w107972]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB hF0
      (w974644 T w738607)
  by_cases hT₀ : t₀ ∈ T
  ·
    obtain ⟨-, M, hM⟩ := hT t₀ hT₀
    have w107972 : w164954 Q N m T t₀ = 0 := by
      simp [w164954, Finset.prod_eq_zero (f := fun β => ‖t₀ - β‖) hT₀ (by simp)]
    have hP : ∏ β ∈ T.erase t₀, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hβ) h.symm)
    have hD : Tendsto (fun w => M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T.erase t₀, ‖w - β‖)
        (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous fun w : ℂ => M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) := by fun_prop
      have := hc.continuousAt.div (w728137 _).continuousAt hP
      simpa [Pi.div_def] using this.tendsto
    have w713276 : ∀ᶠ w in 𝓝 t₀, Q.eval w ≠ 0 := w894379.continuousAt.eventually_ne w686030
    have hle : ∀ᶠ w in 𝓝 t₀, w164954 Q N m T w ≤
        M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T.erase t₀, ‖w - β‖ := by
      filter_upwards [hM, w713276] with w hw hw'
      have hN := w201631 w hw'
      have hsq : N w ^ 2 ≤ (M * ‖w - t₀‖) ^ 2 := pow_le_pow_left₀ hN hw 2
      unfold w164954
      rw [← Finset.mul_prod_erase T (fun β => ‖w - β‖) hT₀]
      rcases eq_or_ne w t₀ with rfl | hw₀
      · simp
      have ha : 0 < ‖w - t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw₀)
      have hP' : 0 ≤ ∏ β ∈ T.erase t₀, ‖w - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      rw [← div_div]
      refine div_le_div_of_nonneg_right ?_ hP'
      rw [div_le_iff₀ ha]
      have hq : 0 ≤ ‖Q.eval w‖ ^ (m + 1) := pow_nonneg (norm_nonneg _) _
      nlinarith [mul_le_mul_of_nonneg_right hsq hq]
    rw [ContinuousAt, w107972]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall hF0) hle
  ·
    have hP : ∏ β ∈ T, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hT₀ (h ▸ hβ))
    have hN : ContinuousAt N t₀ :=
      hcont.continuousAt ((isOpen_ne_fun w894379 continuous_const).mem_nhds w686030)
    exact ((hN.pow 2).mul (w894379.continuousAt.norm.pow (m + 1))).div (w728137 T).continuousAt hP

theorem w626230 : w675827 := by
  intro Q N m k C _ hcont hlocal ⟨t₁, w215227, w624449⟩
  by_contra hinf
  obtain ⟨T, w894881, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Q.natDegree + 2 * k + 1)
  have w579418 : ∀ β ∈ T, Q.eval β ≠ 0 ∧ N β = 0 := fun β hβ => w894881 (Finset.mem_coe.2 hβ)
  have w201631 : ∀ t, Q.eval t ≠ 0 → 0 ≤ N t := fun t ht => by
    obtain ⟨h, -, hh, -⟩ := (hlocal t ht).2.1
    exact hh ▸ norm_nonneg _
  have hT : ∀ β ∈ T, Q.eval β ≠ 0 ∧ ∃ M, ∀ᶠ w in 𝓝 β, N w ≤ M * ‖w - β‖ := fun β hβ =>
    ⟨(w579418 β hβ).1, (hlocal β (w579418 β hβ).1).2.2 (w579418 β hβ).2⟩
  have w738607 : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k :=
    fun t ht => (hlocal t ht).1
  set F := w164954 Q N m T with hF
  have hFc : Continuous F := w151242 hcont w201631 w738607 hT
  have hF0 : ∀ t, 0 ≤ F t := fun t => by
    simp only [hF, w164954]
    positivity
  have w601808 : ∀ t, 0 < F t → Q.eval t ≠ 0 ∧ t ∉ T := by
    intro t ht
    refine ⟨fun h0 => ?_, fun htT => ?_⟩
    · simp [hF, w164954, h0] at ht
    · simp [hF, w164954, (w579418 t htT).2] at ht
  have w072975 : ∀ t ∉ T, 0 < ∏ β ∈ T, ‖t - β‖ := fun t ht =>
    Finset.prod_pos fun β hβ => norm_pos_iff.2 (sub_ne_zero.2 fun h => ht (h ▸ hβ))
  have w566531 : 0 < F t₁ := by
    have w437193 : t₁ ∉ T := fun h => w624449 (w579418 t₁ h).2
    simp only [hF, w164954]
    exact div_pos (mul_pos (pow_pos (lt_of_le_of_ne (w201631 t₁ w215227) (Ne.symm w624449)) 2)
      (pow_pos (norm_pos_iff.2 w215227) _)) (w072975 t₁ w437193)
  have w705575 : Tendsto F (cocompact ℂ) (𝓝 0) :=
    squeeze_zero hF0 (w974644 T w738607)
      (w349072 Q C k T (by omega))
  obtain ⟨s, hs⟩ := hFc.exists_forall_ge' t₁
    ((w705575.eventually (gt_mem_nhds w566531)).mono fun _ h => h.le)
  have hFs : 0 < F s := w566531.trans_le (hs t₁)
  set P : ℂ[X] := ∏ β ∈ T, (X - Polynomial.C β) with hP
  have w830181 : ∀ w, ‖P.eval w‖ = ∏ β ∈ T, ‖w - β‖ := fun w => by
    simp [hP, eval_prod, norm_prod]
  have hopen : IsOpen {t | F t = F s} := by
    refine isOpen_iff_mem_nhds.2 fun t (ht : F t = F s) => ?_
    obtain ⟨w717004, htT⟩ := w601808 t (ht ▸ hFs)
    have w462405 : P.eval t ≠ 0 := norm_ne_zero_iff.1 ((w830181 t).symm ▸ (w072975 t htT).ne')
    obtain ⟨h, han, hh, hle⟩ := (hlocal t w717004).2.1
    set G : ℂ → ℂ := fun w => h w ^ 2 * Q.eval w ^ (m + 1) / P.eval w with hG
    have w877354 : ∀ w, ‖G w‖ = ‖h w‖ ^ 2 * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T, ‖w - β‖ := fun w => by
      simp only [hG, norm_div, norm_mul, norm_pow, w830181]
    have hd : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ G w := by
      filter_upwards [han.eventually_analyticAt, P.continuous.continuousAt.eventually_ne w462405]
        with w hw w106157
      exact ((hw.differentiableAt.pow 2).mul (Q.differentiableAt.pow _)).div P.differentiableAt w106157
    have w112793 : ‖G t‖ = F s := by
      rw [w877354, hh, ← ht]
      rfl
    have w912953 : ∀ᶠ w in 𝓝 t, ‖G w‖ ≤ F w := by
      filter_upwards [hle] with w hw
      rw [w877354]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hmax : IsLocalMax (norm ∘ G) t := by
      filter_upwards [w912953] with w hw
      exact hw.trans ((hs w).trans w112793.ge)
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hmax, w912953] with w hw w500811
    exact le_antisymm (hs w) (by rw [← w112793, ← hw]; exact w500811)
  have huniv : {t | F t = F s} = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hFc continuous_const, hopen⟩ ⟨s, rfl⟩
  obtain ⟨β, hβ⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  have w490384 : F β = F s := by
    have : β ∈ {t | F t = F s} := huniv ▸ mem_univ β
    exact this
  have w814361 : F β = 0 := by
    simp [hF, w164954, (w579418 β hβ).2]
  exact hFs.ne' (w490384 ▸ w814361)

end w439130.w705092.Order
