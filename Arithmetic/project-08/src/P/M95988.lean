module
public import P.M73945

@[expose] public section

namespace w387988

open PowerSeries Filter Topology

private theorem w697251 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (w186983 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [w186983, coeff_mk]

private theorem w792534 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    w186983 f = w186983 g := by
  ext n
  rw [w697251, w697251, h.iteratedDeriv_eq n]

private theorem w173906 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s + g s) = w186983 f + w186983 g := by
  ext n
  rw [map_add, w697251, w697251, w697251,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem w808539 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s - g s) = w186983 f - w186983 g := by
  ext n
  rw [map_sub, w697251, w697251, w697251,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem w493340 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s * g s) = w186983 f * w186983 g := by
  ext n
  rw [w697251, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [w697251, w697251]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem w416433 (c : ℂ) : w186983 (fun _ ↦ c) = C c := by
  ext n
  rw [w697251, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem w871283 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : w186983 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [w697251, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

private theorem w186980 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    w186983 (fun s ↦ f s ^ n) = w186983 f ^ n := by
  induction n with
  | zero => simpa using w416433 1
  | succ n ih =>
    simp only [pow_succ]
    rw [w493340 (by fun_prop) hf, ih]

private theorem w342942 : w186983 (fun s ↦ s) = X := by
  ext n
  rw [w697251, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp


private theorem w021568 {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (Q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ Q.eval (u t)) 0 ∧
      w186983 (fun t ↦ Q.eval (u t)) = Polynomial.aeval (w186983 u) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add]
    exact ⟨hP.1.add hQ.1, by rw [w173906 hP.1 hQ.1, hP.2, hQ.2]⟩
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq]
    have hk : AnalyticAt ℂ (fun t ↦ u t ^ k) 0 := hu.pow k
    refine ⟨analyticAt_const.mul hk, ?_⟩
    rw [w493340 (f := fun _ ↦ a) analyticAt_const hk, w416433,
      w186980 hu]

private theorem w381632 (P : Polynomial ℂ) (n : ℕ) :
    coeff n (Polynomial.aeval (X : ℂ⟦X⟧) P) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, PowerSeries.algebraMap_eq,
      coeff_C_mul_X_pow]
    split_ifs <;> simp_all

private theorem w804976 {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (μ : ℕ) :
    ∃ (P : Polynomial ℂ) (h : ℂ → ℂ), (∀ n, μ ≤ n → P.coeff n = 0) ∧ AnalyticAt ℂ h 0 ∧
      ∀ w, ψ w = P.eval w + w ^ μ * h w := by
  induction μ with
  | zero => exact ⟨0, ψ, fun n _ ↦ by simp, hψ, fun w ↦ by simp⟩
  | succ μ ih =>
    obtain ⟨P, h, hP, hh, w555506⟩ := ih
    obtain ⟨q, hq⟩ := hh
    refine ⟨P + Polynomial.C (h 0) * Polynomial.X ^ μ, dslope h 0, fun n hn ↦ ?_,
      ⟨_, hq.has_fpower_series_dslope_fslope⟩, fun w ↦ ?_⟩
    · rw [Polynomial.coeff_add, hP n (by omega), Polynomial.coeff_C_mul_X_pow]
      simp [show n ≠ μ by omega]
    · have hd := sub_smul_dslope h 0 w
      rw [sub_zero, smul_eq_mul] at hd
      rw [w555506 w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
      linear_combination (-(w ^ μ)) * hd

private theorem w248803 {U : ℂ⟦X⟧} (hU : constantCoeff U = 0) (Q : Polynomial ℂ) :
    constantCoeff (Polynomial.aeval U Q) = Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, hU, Polynomial.coeff_monomial,
      PowerSeries.algebraMap_eq, constantCoeff_C]
    rcases k with _ | k <;> simp

private theorem w288639 {U : ℂ⟦X⟧} (hU : U ≠ 0) (w416294 : constantCoeff U = 0)
    {D : Polynomial ℂ} {μ : ℕ} (hD : ∀ n, μ ≤ n → D.coeff n = 0)
    (hdvd : U ^ μ ∣ Polynomial.aeval U D) : D = 0 := by
  by_contra w713276
  set k := D.natTrailingDegree
  have hk : D.coeff k ≠ 0 := by
    rw [← Polynomial.trailingCoeff]
    exact mt Polynomial.trailingCoeff_eq_zero.mp w713276
  have w062121 : k < μ := by
    by_contra h
    exact hk (hD k (by omega))
  obtain ⟨D', hD'⟩ : Polynomial.X ^ k ∣ D := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : D'.coeff 0 ≠ 0 := by
    have := Polynomial.coeff_X_pow_mul D' k 0
    rw [zero_add, ← hD'] at this
    rwa [← this]
  obtain ⟨w, hw⟩ := hdvd
  rw [hD', map_mul, map_pow, Polynomial.aeval_X,
    show μ = k + (μ - k) by omega, pow_add, mul_assoc] at hw
  have hw' := mul_left_cancel₀ (pow_ne_zero k hU) hw
  have := congrArg constantCoeff hw'
  rw [w248803 w416294, map_mul, map_pow, w416294, zero_pow (by omega), zero_mul] at this
  exact h0 this

theorem w104397 : w141193 := by
  intro j₀ F G ψ φ hF hG hψ w736210 w748697 w611189 hφ
  set u : ℂ → ℂ := fun t ↦ G t - j₀ with w428303
  have hu : AnalyticAt ℂ u 0 := hG.sub analyticAt_const
  have hU : w186983 u = w186983 G - C j₀ := by
    rw [w428303, w808539 hG analyticAt_const, w416433]
  have w416294 : constantCoeff (w186983 u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, w697251]
    simp [w428303, w736210]
  have hUne : w186983 u ≠ 0 := by
    intro h
    have hz := w871283 hu h
    obtain ⟨t, ht, ht'⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and w748697).exists
    exact ht' (sub_eq_zero.mp ht)
  have hu0 : u 0 = 0 := by simp [w428303, w736210]
  have key : ∀ μ, trunc μ (w186983 ψ) = trunc μ φ := by
    intro μ
    obtain ⟨P, h, hP, hh, w555506⟩ := w804976 hψ μ
    have w382363 : AnalyticAt ℂ (fun t ↦ h (u t)) 0 := by
      rw [← hu0] at hh
      exact hh.comp hu
    have w577635 := w021568 hu P
    have w739179 := w021568 (u := fun s ↦ s) analyticAt_id P
    have w336358 := w021568 (u := fun s ↦ s) analyticAt_id
      (Polynomial.X ^ μ)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
      w342942] at w336358
    rw [w342942] at w739179
    have w589757 : AnalyticAt ℂ (fun t ↦ u t ^ μ) 0 := hu.pow μ
    have w886106 : trunc μ (w186983 ψ) = P := by
      have hs : w186983 ψ = Polynomial.aeval (X : ℂ⟦X⟧) P + X ^ μ * w186983 h := by
        have w990265 : ψ = fun w ↦ P.eval w + w ^ μ * h w := funext w555506
        rw [w990265, w173906 (f := fun w ↦ P.eval w) (g := fun w ↦ w ^ μ * h w) w739179.1
          (w336358.1.mul hh), w493340 (f := fun w ↦ w ^ μ) w336358.1 hh, w739179.2,
          w336358.2]
      ext n
      rw [coeff_trunc, hs]
      split_ifs with hn
      · rw [map_add, w381632, coeff_X_pow_mul']
        simp [show ¬ μ ≤ n by omega]
      · exact (hP n (by omega)).symm
    have hcomp : w186983 F - C j₀ - Polynomial.aeval (w186983 u) P =
        w186983 u ^ μ * w186983 (fun t ↦ h (u t)) := by
      have w000881 : F =ᶠ[𝓝 0] fun t ↦ j₀ + (P.eval (u t) + u t ^ μ * h (u t)) := by
        filter_upwards [w611189] with t ht
        rw [ht, w555506]
      have w683248 := w021568 hu (Polynomial.X ^ μ)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at w683248
      rw [w792534 w000881,
        w173906 (f := fun _ ↦ j₀) (g := fun t ↦ P.eval (u t) + u t ^ μ * h (u t))
          analyticAt_const (w577635.1.add (w589757.mul w382363)),
        w173906 (f := fun t ↦ P.eval (u t)) (g := fun t ↦ u t ^ μ * h (u t)) w577635.1
          (w589757.mul w382363),
        w493340 (f := fun t ↦ u t ^ μ) w589757 w382363, w416433,
        w577635.2, w683248.2]
      ring
    obtain ⟨g, hg⟩ := hφ μ
    rw [← hU] at hg
    have hD : w186983 u ^ μ ∣
        Polynomial.aeval (w186983 u) (trunc μ (w186983 ψ) - trunc μ φ) := by
      refine ⟨g - w186983 (fun t ↦ h (u t)), ?_⟩
      rw [w886106, map_sub, mul_sub, ← hg, ← hcomp]
      ring
    have hz := w288639 hUne w416294 (D := trunc μ (w186983 ψ) - trunc μ φ)
      (μ := μ) (fun n hn ↦ by
        rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc]
        simp [show ¬ n < μ by omega]) hD
    exact sub_eq_zero.mp hz
  ext n
  have hn := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) (key (n + 1))
  simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at hn
  exact hn.symm

end w387988
