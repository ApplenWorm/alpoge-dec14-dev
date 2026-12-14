module

public import P.M98670
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

namespace w920300.w983485.w966774

open Complex Filter Topology

theorem w287762 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (w713276 : analyticOrderAt f z ≠ ⊤) :
    Tendsto (fun s => (s - z) * (deriv f s / f s)) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt f z : ℂ)) := by
  obtain ⟨g, hg, w101753, hfg⟩ := hf.analyticOrderAt_ne_top.1 w713276
  generalize analyticOrderNatAt f z = n at hfg ⊢
  have hlim : Tendsto (fun s => (n : ℂ) + (s - z) * (deriv g s / g s)) (𝓝[≠] z)
      (𝓝 (n : ℂ)) := by
    have hc : ContinuousAt (fun s => (n : ℂ) + (s - z) * (deriv g s / g s)) z :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
        ((hg.deriv.continuousAt).div hg.continuousAt w101753))
    have := hc.tendsto
    simp only [sub_self, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have w000881 : ∀ᶠ s in 𝓝 z, f s = (s - z) ^ n * g s ∧
      deriv f s = (n : ℂ) * (s - z) ^ (n - 1) * g s + (s - z) ^ n * deriv g s ∧ g s ≠ 0 := by
    filter_upwards [hfg, hfg.eventuallyEq_nhds, hg.eventually_analyticAt,
      hg.continuousAt.eventually_ne w101753] with s hs hs' hgs w741666
    refine ⟨by simpa using hs, ?_, w741666⟩
    rw [hs'.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - z) ^ n) ((n : ℂ) * (s - z) ^ (n - 1)) s := by
      simpa using ((hasDerivAt_id s).sub_const z).fun_pow n
    simpa [smul_eq_mul] using (h1.fun_mul hgs.differentiableAt.hasDerivAt).deriv
  filter_upwards [nhdsWithin_le_nhds w000881, self_mem_nhdsWithin] with s hs w240261
  obtain ⟨h1, h2, h3⟩ := hs
  have hu : s - z ≠ 0 := sub_ne_zero.2 w240261
  have key : (s - z) * ((n : ℂ) * (s - z) ^ (n - 1) * g s + (s - z) ^ n * deriv g s) =
      (s - z) ^ n * ((n : ℂ) * g s + (s - z) * deriv g s) := by
    cases n with
    | zero => ring
    | succ m => rw [Nat.add_sub_cancel]; push_cast; ring
  have hR : (s - z) * (((n : ℂ) * (s - z) ^ (n - 1) * g s + (s - z) ^ n * deriv g s) /
      ((s - z) ^ n * g s)) = (n : ℂ) + (s - z) * (deriv g s / g s) := by
    rw [mul_div_assoc' (s - z) _ ((s - z) ^ n * g s), key,
      mul_div_mul_left _ _ (pow_ne_zero n hu), add_div, mul_div_cancel_right₀ _ h3, mul_div_assoc]
  rw [h1, h2, hR]

open scoped Classical in
theorem w958238 {G : Type*} [Group G] [Fintype G] (sh : G → ℕ → ℝ) (σ : G) (s : ℂ)
    (pj : ℕ × ℕ) : w150584 sh σ (starRingEnd ℂ s) pj = starRingEnd ℂ (w150584 sh σ s pj) := by
  unfold w150584
  split_ifs with h
  · rw [map_mul, Complex.conj_ofReal]
    congr 1
    rw [show -((pj.2 : ℂ) * starRingEnd ℂ s) = starRingEnd ℂ (-((pj.2 : ℂ) * s)) by
        simp only [map_neg, map_mul, map_natCast],
      Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne),
      Complex.conj_natCast]
  · simp

end w920300.w983485.w966774

namespace w920300.w983485

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w055356 (D : v478720 sh) (γ : ℝ) (σ : G) :
    D.v384309 (-γ) σ = starRingEnd ℂ (D.v384309 γ σ) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ s, g s = ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun s => ∏ k, D.fn k s := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℂ → ℂ,
      N = fun s => ∑ k, D.coef σ k * (deriv (D.fn k) s * ∏ j ∈ Finset.univ.erase k, D.fn j s) :=
    ⟨_, rfl⟩
  set ρ : ℂ := 1 / 2 + γ * I with hρ
  have w770969 : (1 / 2 + ((-γ : ℝ) : ℂ) * I) = starRingEnd ℂ ρ := by
    simp only [hρ, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast; ring
  have han : ∀ k z, AnalyticAt ℂ (D.fn k) z := fun k z => Differentiable.analyticAt (D.w112260 k) z
  have w713276 : ∀ k z, analyticOrderAt (D.fn k) z ≠ ⊤ := by
    intro k z htop
    rw [analyticOrderAt_eq_top] at htop
    have h0 : D.fn k = fun _ => 0 :=
      AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => han k w) (fun w _ => analyticAt_const) htop
    exact D.w566979 k 2 (by norm_num) (congrFun h0 2)
  have hres : ∀ z, Tendsto (fun s => (s - z) * g s) (𝓝[≠] z)
      (𝓝 (∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) z : ℂ))) := by
    intro z
    have := tendsto_finsetSum Finset.univ fun k _ =>
      (w966774.w287762 (han k z) (w713276 k z)).const_mul (D.coef σ k)
    refine this.congr fun s => ?_
    rw [hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have w065204 : ∀ s : ℂ, 1 < s.re → g (starRingEnd ℂ s) = starRingEnd ℂ (g s) := by
    intro s hs
    have h1 := D.w930249 σ s hs
    have h2 := D.w930249 σ (starRingEnd ℂ s) (by simpa using hs)
    rw [← hg] at h1 h2
    have h3 : HasSum (w150584 sh σ (starRingEnd ℂ s))
        (starRingEnd ℂ (1 / ((Fintype.card G : ℂ) * (s - 1)) - g s)) := by
      have := Complex.hasSum_conj'.2 h1
      convert this using 1
      funext pj
      exact w966774.w958238 sh σ s pj
    have e := h2.unique h3
    have hc : starRingEnd ℂ (1 / ((Fintype.card G : ℂ) * (s - 1))) =
        1 / ((Fintype.card G : ℂ) * (starRingEnd ℂ s - 1)) := by
      simp only [map_div₀, map_one, map_mul, map_natCast, map_sub]
    rw [map_sub, hc] at e
    exact sub_right_injective e
  have w003307 : ∀ s, (∀ k, D.fn k s ≠ 0) → N s = g s * P s := by
    intro s h
    rw [hN, hP]
    beta_reduce
    rw [hg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => D.fn j s) (Finset.mem_univ k)]
    calc _ = D.coef σ k * (deriv (D.fn k) s / D.fn k s * D.fn k s) *
          ∏ j ∈ Finset.univ.erase k, D.fn j s := by rw [div_mul_cancel₀ _ (h k)]; ring
      _ = _ := by ring
  have w513159 : Differentiable ℂ P := by
    rw [hP]; exact Differentiable.fun_finsetProd fun k _ => D.w112260 k
  have w070265 : Differentiable ℂ N := by
    rw [hN]
    refine Differentiable.fun_sum fun k _ => (differentiable_const _).mul ?_
    exact Differentiable.mul (fun z => ((han k z).deriv).differentiableAt)
      (Differentiable.fun_finsetProd fun j _ => D.w112260 j)
  have hR : ∀ F : ℂ → ℂ, Differentiable ℂ F →
      Differentiable ℂ (fun s => starRingEnd ℂ (F (starRingEnd ℂ s))) := by
    intro F hF z
    have := DifferentiableAt.conj_conj (hF (starRingEnd ℂ z))
    simpa [Function.comp_def] using this
  have hF : (fun s => starRingEnd ℂ (N (starRingEnd ℂ s)) * P s) =
      (fun s => N s * starRingEnd ℂ (P (starRingEnd ℂ s))) := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (2 : ℂ))
      (fun z _ => Differentiable.analyticAt ((hR N w070265).mul w513159) z)
      (fun z _ => Differentiable.analyticAt (w070265.mul (hR P w513159)) z) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have hs' : 1 < (starRingEnd ℂ s).re := by simpa using hs
    rw [w003307 s fun k => D.w566979 k s (by linarith),
      w003307 (starRingEnd ℂ s) fun k => D.w566979 k _ (by linarith), w065204 s hs, map_mul,
      Complex.conj_conj]
    ring
  have hnz : ∀ z, ∀ᶠ s in 𝓝[≠] z, ∀ k, D.fn k s ≠ 0 := fun z =>
    Filter.eventually_all.2 fun k =>
      ((han k z).eventually_eq_zero_or_eventually_ne_zero).resolve_left
        fun h => w713276 k z (analyticOrderAt_eq_top.2 h)
  have htc : Tendsto (starRingEnd ℂ) (𝓝[≠] (starRingEnd ℂ ρ)) (𝓝[≠] ρ) := by
    have := (Complex.continuous_conj.continuousWithinAt (s := {starRingEnd ℂ ρ}ᶜ)
      (x := starRingEnd ℂ ρ)).tendsto_nhdsWithin (t := {ρ}ᶜ) (fun w hw h => hw (by
        rw [Set.mem_singleton_iff] at h ⊢; rw [← h, Complex.conj_conj]))
    rwa [Complex.conj_conj] at this
  have w949237 : ∀ᶠ s in 𝓝[≠] (starRingEnd ℂ ρ), g s = starRingEnd ℂ (g (starRingEnd ℂ s)) := by
    filter_upwards [hnz (starRingEnd ℂ ρ), htc.eventually (hnz ρ)] with s h1 h2
    have e := congrFun hF s
    rw [w003307 s h1, w003307 (starRingEnd ℂ s) h2, map_mul] at e
    have hp1 : P s ≠ 0 := by rw [hP]; exact Finset.prod_ne_zero_iff.2 fun k _ => h1 k
    have hp2 : starRingEnd ℂ (P (starRingEnd ℂ s)) ≠ 0 := by
      rw [map_ne_zero, hP]; exact Finset.prod_ne_zero_iff.2 fun k _ => h2 k
    have hz : (g s - starRingEnd ℂ (g (starRingEnd ℂ s))) *
        (P s * starRingEnd ℂ (P (starRingEnd ℂ s))) = 0 := by linear_combination -e
    exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right (mul_ne_zero hp1 hp2))
  have T1 := hres (starRingEnd ℂ ρ)
  have w074002 : Tendsto (fun s => (s - starRingEnd ℂ ρ) * g s) (𝓝[≠] (starRingEnd ℂ ρ))
      (𝓝 (starRingEnd ℂ (∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) ρ : ℂ)))) := by
    have := (Complex.continuous_conj.tendsto _).comp ((hres ρ).comp htc)
    refine this.congr' ?_
    filter_upwards [w949237] with s hs
    simp only [Function.comp_apply, map_mul, map_sub, Complex.conj_conj]
    rw [hs]
  have e := tendsto_nhds_unique T1 w074002
  unfold v478720.v384309
  rw [w770969]
  exact e

end w920300.w983485
