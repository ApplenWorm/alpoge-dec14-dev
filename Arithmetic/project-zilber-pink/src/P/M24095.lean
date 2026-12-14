module

public import P.M69340
public import P.M86562

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set Nat
open w883580.w491361

theorem w058889 {u : ℝ → ℝ} {s : Set ℝ} :
    IntegrableOn (fun t => (u t : ℂ)) s ↔ IntegrableOn u s :=
  ⟨fun h => by simpa using h.re, fun h => h.ofReal⟩

theorem w617968 {R : Type*} [CommRing R] (r t : R) (n : ℕ) :
    (-r) ^ n * (-t) ^ n = (r * t) ^ n := by
  rw [← mul_pow, neg_mul_neg]

theorem w363279 {f : ℝ → ℝ} {σ σ' : ℝ} (hle : σ ≤ σ')
    (h : IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => f t * rexp (-σ' * t)) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => rexp ((σ - σ') * t)) := by fun_prop
  have hm : AEStronglyMeasurable (fun t : ℝ => f t * rexp (-σ' * t))
      (volume.restrict (Ioi 0)) := by
    refine (h.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine Integrable.mono h hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)

theorem w785026 {f : ℝ → ℝ} {F : ℂ → ℂ} {σ₀ σ₁ σ₂ t₀ : ℝ}
    (h₁₂ : σ₁ < σ₂)
    (hpos : ∀ t ≥ t₀, 0 ≤ f t)
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Set.Ioi 0))
    (hF : ∀ σ : ℝ, σ₀ < σ → σ < σ₂ → AnalyticAt ℂ F σ)
    (w915532 : ∀ σ : ℝ, σ₁ < σ → σ < σ₂ →
      F σ = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-(σ : ℂ) * t)) :
    ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Set.Ioi 0) := by
  intro σ w732630
  by_contra w413779
  set S : Set ℝ := {τ | IntegrableOn (fun t : ℝ => f t * rexp (-τ * t)) (Ioi 0)} with hS
  have hbelow : ∀ τ ∈ S, σ < τ := fun τ hτ => by
    by_contra h
    exact w413779 (w363279 (not_lt.1 h) hτ)
  have w713276 : S.Nonempty := ⟨σ₁ + 1, hint _ (by linarith)⟩
  have hbdd : BddBelow S := ⟨σ, fun τ hτ => (hbelow τ hτ).le⟩
  set σs := sInf S with w087689
  have w619246 : σ ≤ σs := le_csInf w713276 (fun τ hτ => (hbelow τ hτ).le)
  have hgt : ∀ τ : ℝ, σs < τ → τ ∈ S := fun τ hτ => by
    obtain ⟨τ', w031627, hτ'⟩ := exists_lt_of_csInf_lt w713276 hτ
    exact w363279 hτ'.le w031627
  have w711853 : σs ≤ σ₁ := by
    by_contra h
    have hmem : (σ₁ + σs) / 2 ∈ S := hint _ (by linarith)
    have := csInf_le hbdd hmem
    linarith
  have w853175 : σs < σ₂ := lt_of_le_of_lt w711853 h₁₂
  set g : ℝ → ℂ := fun t => (f t : ℂ) with w697879
  have hgint : ∀ τ : ℝ, σs < τ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := fun τ hτ => by
    have hc : (fun t : ℝ => g t * Complex.exp (-(τ : ℂ) * t)) =
        fun t => ((f t * rexp (-τ * t) : ℝ) : ℂ) := by
      funext t
      simp only [w697879]
      push_cast
      ring_nf
    rw [hc]
    exact w058889.2 (hgt τ hτ)
  have w531587 : AnalyticOnNhd ℂ (w936423 g) {s : ℂ | σs < s.re} :=
    (w945255 hgint).analyticOnNhd (w261724 σs)
  have w157966 : ∀ x : ℝ, AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) x := fun x => by
    rw [show (fun y : ℝ => (y : ℂ)) = ⇑Complex.ofRealCLM from
      funext fun y => (Complex.ofRealCLM_apply y).symm]
    exact Complex.ofRealCLM.analyticAt x
  have w688553 : ∀ x : ℝ, σs < x → x < σ₂ → F x = w936423 g x := by
    have h1 : AnalyticOnNhd ℝ (fun x : ℝ => F x) (Ioo σs σ₂) := fun x hx =>
      ((hF x (by linarith [hx.1]) hx.2).restrictScalars (𝕜 := ℝ)).comp (w157966 x)
    have h2 : AnalyticOnNhd ℝ (fun x : ℝ => w936423 g x) (Ioo σs σ₂) := fun x hx =>
      ((w531587 (x : ℂ) (by simpa using hx.1)).restrictScalars (𝕜 := ℝ)).comp (w157966 x)
    have hx₀ : (σ₁ + σ₂) / 2 ∈ Ioo σs σ₂ := ⟨by linarith, by linarith⟩
    have w000881 : (fun x : ℝ => F x) =ᶠ[𝓝 ((σ₁ + σ₂) / 2)] (fun x : ℝ => w936423 g x) := by
      filter_upwards [Ioo_mem_nhds (show σ₁ < (σ₁ + σ₂) / 2 by linarith)
        (show (σ₁ + σ₂) / 2 < σ₂ by linarith)] with x hx
      exact w915532 x hx.1 hx.2
    intro x hx hx'
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_Ioo hx₀ w000881 ⟨hx, hx'⟩
  obtain ⟨η₁, hη₁, w866928⟩ := (hF σs (by linarith) w853175).exists_ball_analyticOnNhd
  set η : ℝ := min η₁ (σ₂ - σs) with w086375
  have hη : 0 < η := lt_min hη₁ (by linarith)
  have w602455 : AnalyticOnNhd ℂ F (Metric.ball (σs : ℂ) η) :=
    w866928.mono (Metric.ball_subset_ball (min_le_left _ _))
  have w943700 : η ≤ σ₂ - σs := min_le_right _ _
  set a : ℝ := σs + η / 4 with w112074
  set r : ℝ := 3 * η / 8 with w125413
  have ha : σs < a := by rw [w112074]; linarith
  have hr : 0 < r := by rw [w125413]; positivity
  have w398367 : a < σ₂ := by rw [w112074]; linarith
  have hFa : AnalyticAt ℂ F (a : ℂ) := hF a (by linarith) w398367
  have w364312 : AnalyticAt ℂ (w936423 g) (a : ℂ) := w531587 (a : ℂ) (by simpa using ha)
  have w703955 : F =ᶠ[𝓝 (a : ℂ)] w936423 g := by
    refine (hFa.frequently_eq_iff_eventually_eq w364312).1 ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx =>
          Set.mem_compl_singleton_iff.2
            (Complex.ofReal_injective.ne (ne_of_gt (show a < x from hx))))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT w398367] with x hx
    exact w688553 x (lt_trans ha hx.1) hx.2
  have w329790 : Metric.ball (a : ℂ) (η / 2) ⊆ Metric.ball (σs : ℂ) η := by
    apply Metric.ball_subset_ball'
    have hd : dist (a : ℂ) (σs : ℂ) = η / 4 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      rw [w112074]
      ring
    rw [hd]
    linarith
  have hdiff : DifferentiableOn ℂ F (Metric.ball (a : ℂ) (η / 2)) :=
    (w602455.mono w329790).differentiableOn
  have hz : ((a - r : ℝ) : ℂ) ∈ Metric.ball (a : ℂ) (η / 2) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show a - r - a = -r by ring, abs_neg, abs_of_pos hr, w125413]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have w292462 : ∀ n : ℕ, ∀ τ : ℝ, σs < τ → IntegrableOn
      (fun t : ℝ => ((-(t : ℂ)) ^ n * g t) * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := by
    intro n
    induction n with
    | zero => intro τ hτ; simpa using hgint τ hτ
    | succ n ih =>
      intro τ hτ
      exact IntegrableOn.congr_fun (w256452 ih τ hτ) (fun t _ => by ring)
        measurableSet_Ioi
  have w898421 : ∀ n : ℕ, IntegrableOn (fun t : ℝ => t ^ n * (f t * rexp (-a * t))) (Ioi 0) := by
    intro n
    refine Integrable.mono (w292462 n a ha)
      ((by fun_prop : Continuous fun t : ℝ => t ^ n).aestronglyMeasurable.mul
        (hgt a ha).aestronglyMeasurable) (ae_of_all _ fun t => le_of_eq ?_)
    simp [w697879, norm_mul, norm_pow, Complex.norm_exp]
    ring
  have w868616 : ∀ u : ℝ → ℝ,
      (((∫ t in Ioi (0 : ℝ), u t) : ℝ) : ℂ) = ∫ t in Ioi (0 : ℝ), ((u t : ℝ) : ℂ) :=
    fun u => integral_ofReal.symm
  have w220495 : ∀ n : ℕ, (n ! : ℂ)⁻¹ • (((a - r : ℝ) : ℂ) - (a : ℂ)) ^ n •
      iteratedDeriv n F (a : ℂ) =
      (((∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t))) : ℝ) : ℂ) := by
    intro n
    rw [w703955.iteratedDeriv_eq n, w682567 n hgint (by simpa using ha), w936423,
      smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul, w868616]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [w697879]
    push_cast
    rw [← w617968 (r : ℂ) (t : ℂ) n]
    ring
  have w600187 : HasSum (fun n : ℕ =>
      (((∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t))) : ℝ) : ℂ))
      (F ((a - r : ℝ) : ℂ)) := by
    convert hT using 1
    funext n
    exact (w220495 n).symm
  have w987705 := Complex.summable_ofReal.1 w600187.summable
  have hint' : a - r ∈ S := w412711 hr.le (le_max_right t₀ 0)
    (fun t ht => hpos t (le_trans (le_max_left _ _) ht.le)) w898421 w987705
  have hle := csInf_le hbdd hint'
  rw [← w087689, w112074, w125413] at hle
  linarith

end w883580
