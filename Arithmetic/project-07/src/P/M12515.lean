module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma w310208 {φ : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (t : ℂ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval (t • x) φ = t ^ n * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n = d 0 + d 1 := by
    rw [hφ.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum,
      Fin.sum_univ_two]
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, hn, pow_add]
  ring

private lemma w441897 (q : Polynomial ℂ) (C r : ℝ) (μ : ℕ) (hr : 0 < r)
    (h : ∀ t : ℂ, ‖t‖ ≤ r → ‖q.eval t‖ ≤ C * ‖t‖ ^ μ) : ∀ n < μ, q.coeff n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  obtain ⟨q₁, rfl⟩ : Polynomial.X ^ n ∣ q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => ih d hd (hd.trans hn)
  simp only [Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have hlim : Filter.Tendsto (fun t : ℝ => ‖q₁.eval (t : ℂ)‖) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ‖q₁.eval 0‖) := by
    have hc : Continuous fun t : ℝ => ‖q₁.eval (t : ℂ)‖ :=
      (q₁.continuous.comp Complex.continuous_ofReal).norm
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have w537308 : Filter.Tendsto (fun t : ℝ => |C| * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun t : ℝ => |C| * t) (nhds 0) (nhds (|C| * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have w000881 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖q₁.eval (t : ℂ)‖ ≤ |C| * t := by
    have hmem : Set.Ioo (0 : ℝ) (min r 1) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min hr one_pos)
    filter_upwards [hmem] with t ht
    have w846707 : 0 < t := ht.1
    have w592256 : t ≤ r := ht.2.le.trans (min_le_left _ _)
    have w038255 : t ≤ 1 := ht.2.le.trans (min_le_right _ _)
    have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos w846707]
    have hb := h t (by rw [hnorm]; exact w592256)
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, hnorm]
      at hb
    have hμ : t ^ μ ≤ t ^ n * t := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one w846707.le w038255 hn
    have w147913 : 0 < t ^ n := pow_pos w846707 n
    have hC : C * t ^ μ ≤ |C| * (t ^ n * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg w846707.le μ)).trans
        (mul_le_mul_of_nonneg_left hμ (abs_nonneg C))
    nlinarith [norm_nonneg (q₁.eval (t : ℂ))]
  have hle : ‖q₁.eval 0‖ ≤ 0 := le_of_tendsto_of_tendsto hlim w537308 w000881
  exact norm_le_zero_iff.1 hle

private lemma w805299 (G : MvPolynomial (Fin 2) ℂ) (C r : ℝ) (μ : ℕ)
    (hr : 0 < r) (h : ∀ x : Fin 2 → ℂ, ‖x‖ ≤ r → ‖MvPolynomial.eval x G‖ ≤ C * ‖x‖ ^ μ)
    (s : Fin 2 →₀ ℕ) (hs : s.degree < μ) : G.coeff s = 0 := by
  have hcomp : MvPolynomial.homogeneousComponent s.degree G = 0 := by
    set n := s.degree with hn
    by_cases hN : G.totalDegree < n
    · exact MvPolynomial.homogeneousComponent_eq_zero _ _ hN
    refine (MvPolynomial.homogeneousComponent_isHomogeneous n G).eq_zero_of_forall_eval_eq_zero
      fun x => ?_
    set q : Polynomial ℂ := ∑ k ∈ Finset.range (G.totalDegree + 1),
      Polynomial.monomial k (MvPolynomial.eval x (MvPolynomial.homogeneousComponent k G)) with hq
    have w834336 : ∀ t : ℂ, q.eval t = MvPolynomial.eval (t • x) G := by
      intro t
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [hq, Polynomial.eval_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_monomial,
        w310208 (MvPolynomial.homogeneousComponent_isHomogeneous k G), mul_comm]
    have w686118 : q.coeff n = MvPolynomial.eval x (MvPolynomial.homogeneousComponent n G) := by
      rw [hq, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
      · simp
      · intro k _ hk
        simp [Polynomial.coeff_monomial, hk]
      · intro hn'
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hN))) hn'
    rw [← w686118]
    have hx1 : 0 < ‖x‖ + 1 := by positivity
    refine w441897 q (|C| * (‖x‖ + 1) ^ μ) (r / (‖x‖ + 1)) μ
      (div_pos hr hx1) (fun t ht => ?_) n hs
    rw [w834336]
    have htx : ‖t • x‖ ≤ ‖t‖ * (‖x‖ + 1) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
    have w592256 : ‖t • x‖ ≤ r := by
      refine htx.trans ?_
      rwa [le_div_iff₀ hx1] at ht
    refine (h _ w592256).trans ?_
    have w462571 : ‖t • x‖ ^ μ ≤ (‖t‖ * (‖x‖ + 1)) ^ μ :=
      pow_le_pow_left₀ (norm_nonneg _) htx μ
    calc C * ‖t • x‖ ^ μ ≤ |C| * ‖t • x‖ ^ μ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (‖t‖ * (‖x‖ + 1)) ^ μ := mul_le_mul_of_nonneg_left w462571 (abs_nonneg C)
      _ = |C| * (‖x‖ + 1) ^ μ * ‖t‖ ^ μ := by rw [mul_pow]; ring
  have := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff s) hcomp
  simpa [MvPolynomial.coeff_homogeneousComponent] using this

private lemma w901979 (hO : w828645) (τ : ℍ) (h0 : w949631 τ ≠ 0)
    (h1 : w949631 τ ≠ 1728) : ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ w : ℂ, ‖w‖ < r → ∃ z : ℍ, w949631 z = w949631 τ + w ∧ dist z τ ≤ K * ‖w‖ := by
  set F : ℂ → ℂ := fun z => w949631 (ofComplex z) with hF
  have w472461 : analyticOrderAt (fun z => F z - w949631 τ) (τ : ℂ) = (1 : ℕ) := by
    have := hO τ
    simpa [h0, h1] using this
  have han : AnalyticAt ℂ (fun z => F z - w949631 τ) τ := by
    by_contra hna
    rw [analyticOrderAt_of_not_analyticAt hna] at w472461
    simp at w472461
  obtain ⟨g, hg, hg0, hfg⟩ := han.analyticOrderAt_eq_natCast.1 w472461
  have w104645 : AnalyticAt ℂ F τ := by
    simpa using han.fun_add (analyticAt_const (v := w949631 τ))
  have hderiv : HasDerivAt (fun z => F z - w949631 τ) (g τ) τ := by
    have h2 : HasDerivAt (fun z => ((z : ℂ) - τ) ^ 1 • g z) (g τ) τ := by
      have := ((hasDerivAt_id (τ : ℂ)).sub_const (τ : ℂ)).fun_mul hg.differentiableAt.hasDerivAt
      simpa using this
    exact h2.congr_of_eventuallyEq hfg
  have w995398 : deriv F τ ≠ 0 := by
    have : HasDerivAt F (g τ) τ := by simpa using hderiv.add_const (w949631 τ)
    rw [this.deriv]
    exact hg0
  set φ := w104645.hasStrictDerivAt.localInverse _ _ _ w995398 with w121837
  have hφ : HasStrictDerivAt φ (deriv F τ)⁻¹ (F τ) := HasStrictDerivAt.to_localInverse ..
  have w968312 : φ (F τ) = τ := HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ y in nhds (F τ), F (φ y) = y := HasStrictDerivAt.eventually_right_inverse ..
  have w074585 : F τ = w949631 τ := by simp [hF, ofComplex_apply]
  obtain ⟨c, hc⟩ := hφ.hasDerivAt.isBigO_sub.bound
  have w588651 : ∀ᶠ y in nhds (F τ), τ.im / 2 < (φ y).im := by
    have ht : Filter.Tendsto (fun y => (φ y).im) (nhds (F τ)) (nhds τ.im) := by
      have := (Complex.continuous_im.tendsto _).comp hφ.hasDerivAt.continuousAt.tendsto
      rw [w968312] at this
      exact this
    exact ht.eventually (lt_mem_nhds (by linarith [τ.im_pos]))
  have w000881 : ∀ᶠ y in nhds (w949631 τ), ∃ z : ℍ, w949631 z = y ∧
      dist z τ ≤ 2 * |c| / τ.im * ‖y - w949631 τ‖ := by
    rw [← w074585]
    filter_upwards [hright, hc, w588651] with y hy w924030 w265220
    have hpos : 0 < (φ y).im := lt_trans (by linarith [τ.im_pos]) w265220
    refine ⟨ofComplex (φ y), ?_, ?_⟩
    · exact hy
    · have hcoe : ((ofComplex (φ y) : ℍ) : ℂ) = φ y := by
        rw [ofComplex_apply_of_im_pos hpos]
      have w670976 : (ofComplex (φ y)).im = (φ y).im := by
        rw [UpperHalfPlane.im, hcoe]
      refine (dist_le_dist_coe_div_sqrt _ _).trans ?_
      rw [hcoe, w670976]
      have hτ := τ.im_pos
      have hsq : τ.im / 2 ≤ √((φ y).im * τ.im) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith
      have hd : dist (φ y) (τ : ℂ) ≤ |c| * ‖y - F τ‖ := by
        rw [dist_eq_norm]
        rw [w968312] at w924030
        exact w924030.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))
      calc dist (φ y) (τ : ℂ) / √((φ y).im * τ.im) ≤ dist (φ y) (τ : ℂ) / (τ.im / 2) :=
            div_le_div_of_nonneg_left dist_nonneg (by positivity) hsq
        _ ≤ |c| * ‖y - F τ‖ / (τ.im / 2) := by gcongr
        _ = 2 * |c| / τ.im * ‖y - F τ‖ := by field_simp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 w000881
  refine ⟨r, 2 * |c| / τ.im, hr, by have := τ.im_pos; positivity, fun w hw => ?_⟩
  obtain ⟨z, hz, w775185⟩ := hball (y := w949631 τ + w) (by rwa [dist_eq_norm, add_sub_cancel_left])
  exact ⟨z, hz, by rwa [add_sub_cancel_left] at w775185⟩

theorem w662599 (hT : w434199) (P : MvPolynomial (Fin 2) ℂ) (τ₀ : Fin 2 → ℍ)
    (w242663 : ∀ i, w949631 (τ₀ i) ≠ 0 ∧ w949631 (τ₀ i) ≠ 1728) (μ : ℕ)
    (hP : ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < δ → dist z₁ (τ₀ 0) ≤ ε →
      dist z₂ (τ₀ 1) ≤ ε → ‖MvPolynomial.eval ![w949631 z₁, w949631 z₂] P‖ ≤ C * ε ^ μ)
    (s : Fin 2 →₀ ℕ) (hs : s 0 + s 1 < μ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w949631 (τ₀ i))) P).coeff s = 0 := by
  obtain ⟨C, δ, hδ, hPb⟩ := hP
  choose r K hr hK hpre using fun i => w901979 hT.w308158 (τ₀ i) (w242663 i).1 (w242663 i).2
  set G := MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w949631 (τ₀ i))) P with w281082
  have hG : ∀ x : Fin 2 → ℂ,
      MvPolynomial.eval x G = MvPolynomial.eval (fun i => w949631 (τ₀ i) + x i) P := by
    intro x
    change MvPolynomial.aeval x G = MvPolynomial.aeval (fun i => w949631 (τ₀ i) + x i) P
    rw [w281082, MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
    congr 2
    funext i
    simp [add_comm]
  set K' := K 0 + K 1 with hK'
  have w382530 : 0 ≤ K' := add_nonneg (hK 0) (hK 1)
  have w285144 : ∀ i, K i ≤ K' := by
    intro i
    fin_cases i
    · exact le_add_of_nonneg_right (hK 1)
    · exact le_add_of_nonneg_left (hK 0)
  set ρ := min (min (r 0) (r 1) / 2) (δ / (2 * (K' + 1))) with hρ
  have w401770 : 0 < ρ := lt_min (by have := hr 0; have := hr 1; positivity) (by positivity)
  have hb : ∀ x : Fin 2 → ℂ, ‖x‖ ≤ ρ → ‖MvPolynomial.eval x G‖ ≤ C * K' ^ μ * ‖x‖ ^ μ := by
    intro x hx
    have hxi : ∀ i, ‖x i‖ < r i := by
      intro i
      have w159613 : min (r 0) (r 1) ≤ r i := by
        fin_cases i
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hri := hr i
      have : ρ ≤ min (r 0) (r 1) / 2 := min_le_left _ _
      have : 0 < min (r 0) (r 1) := lt_min (hr 0) (hr 1)
      calc ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
        _ < r i := by linarith
    choose z hz w775185 using fun i => hpre i (x i) (hxi i)
    have hdist : ∀ i, dist (z i) (τ₀ i) ≤ K' * ‖x‖ := fun i =>
      (w775185 i).trans (mul_le_mul (w285144 i) (norm_le_pi_norm x i) (norm_nonneg _) w382530)
    have hε : K' * ‖x‖ < δ := by
      have h1 : ρ ≤ δ / (2 * (K' + 1)) := min_le_right _ _
      have h2 : K' * ‖x‖ ≤ (K' + 1) * ρ :=
        mul_le_mul (by linarith) hx (norm_nonneg _) (by linarith)
      have h3 : (K' + 1) * ρ ≤ (K' + 1) * (δ / (2 * (K' + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h4 : (K' + 1) * (δ / (2 * (K' + 1))) = δ / 2 := by field_simp
      linarith
    have hbound := hPb (z 0) (z 1) (K' * ‖x‖) hε (hdist 0) (hdist 1)
    have heq : ![w949631 (z 0), w949631 (z 1)] = fun i => w949631 (τ₀ i) + x i := by
      funext i
      fin_cases i <;> simp [hz]
    rw [hG, ← heq]
    calc _ ≤ C * (K' * ‖x‖) ^ μ := hbound
      _ = C * K' ^ μ * ‖x‖ ^ μ := by rw [mul_pow, mul_assoc]
  exact w805299 G (C * K' ^ μ) ρ μ w401770 hb s
    (by rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two])

end w387988
