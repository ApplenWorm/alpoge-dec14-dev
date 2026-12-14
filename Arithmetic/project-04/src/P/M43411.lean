import P.M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.Core.w410736
open w772194 (v506607 w142498)

variable {N : ℕ} {Y : Type} [TopologicalSpace Y]

private def v455516 (R : w166840 Y N) (ξ : v506607 N) (e : Y → ℂ) (w : Y) : ℝ :=
  (w142498 (R.p w - ξ) + ‖1 - e w‖ ^ 2) / (1 + w142498 (R.p w) + ‖1 - e w‖ ^ 2)

private lemma w584610 (u : v506607 N) : 0 ≤ w142498 u := Finset.sum_nonneg fun _ _ => by positivity

private lemma w612437 (u : v506607 N) : ‖u‖ ^ 2 ≤ w142498 u := by
  have h : ‖u‖ ≤ Real.sqrt (w142498 u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine (Real.le_sqrt (norm_nonneg _) (w584610 u)).2 ?_
    exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (w584610 u)).1 h

private lemma w375195 (u : v506607 N) : w142498 u ≤ N * ‖u‖ ^ 2 := by
  unfold w142498
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma w596067 (v ξ : v506607 N) : w142498 v ≤ 2 * w142498 (v - ξ) + 2 * w142498 ξ := by
  unfold w142498
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖v i‖ ≤ ‖(v - ξ) i‖ + ‖ξ i‖ := by
    simpa [Pi.sub_apply] using norm_le_norm_sub_add (v i) (ξ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖(v - ξ) i‖ - ‖ξ i‖)]

private lemma w086785 : Continuous (w142498 : v506607 N → ℝ) := by
  unfold w142498; fun_prop

omit [TopologicalSpace Y] in
private lemma v138230 (R : w166840 Y N) (e : Y → ℂ) (w : Y) : 0 < 1 + w142498 (R.p w) + ‖1 - e w‖ ^ 2 := by
  have := w584610 (R.p w); positivity

omit [TopologicalSpace Y] in
private lemma w622393 (R : w166840 Y N) (ξ : v506607 N) (e : Y → ℂ) (w : Y) : 0 ≤ v455516 R ξ e w := by
  unfold v455516; have := w584610 (R.p w - ξ); have := v138230 R e w; positivity

private lemma w816097 {m a t P : ℝ} (hm : m ≤ 1) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : m * (1 + P) ≤ a) :
    m ≤ (a + t) / (1 + P + t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma w313402 (hS : w742713) {R : w166840 Y N} (hR : R.w169128) (ξ : v506607 N) {e : Y → ℂ}
    (he : R.w750543 e) : ContinuousOn (v455516 R ξ e) R.Ω := by
  obtain ⟨hp, -, -, -, -, w938110, -, -⟩ := hS N Y R hR
  have w682459 := w938110 e he
  have h1 : ContinuousOn (fun w => ‖1 - e w‖ ^ 2) R.Ω := ((continuousOn_const.sub w682459).norm).pow 2
  refine ContinuousOn.div ((w086785.comp_continuousOn (hp.sub continuousOn_const)).add h1)
    ((continuousOn_const.add (w086785.comp_continuousOn hp)).add h1) fun w _ => (v138230 R e w).ne'

private lemma w875142 (hS : w742713) {R : w166840 Y N} (hR : R.w169128) {ξ : v506607 N}
    {e : Y → ℂ} (hξ : MvPolynomial.eval ξ R.Δ ≠ 0) (he : R.w750543 e) (w254759 : ∀ w ∈ R.v288850 ξ, e w = 0 ∨ e w = 1)
    (V : Y → Set Y) (hV : ∀ w ∈ R.v288850 ξ, e w = 1 → V w ∈ 𝓝[R.Ω] w) :
    ∃ c > 0, ∀ w ∈ R.Ω, c ≤ v455516 R ξ e w ∨ ∃ w₀ ∈ R.v288850 ξ, e w₀ = 1 ∧ w ∈ V w₀ := by
  obtain ⟨-, -, w345188, -, -, -, -, -⟩ := hS N Y R hR
  have hopen : IsOpen {ζ : v506607 N | MvPolynomial.eval ζ R.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
  obtain ⟨σ, hσ, hbij⟩ := w345188 (ball ξ ρ) isOpen_ball (convex_ball ξ ρ) fun ζ hζ => hball hζ
  have w509855 : ξ ∈ ball ξ ρ := mem_ball_self hρ
  have w000881 : ∀ k, ∀ᶠ ζ in 𝓝 ξ,
      (e (σ k ξ) = 1 → σ k ζ ∈ V (σ k ξ)) ∧ (e (σ k ξ) = 0 → ‖e (σ k ζ)‖ < 1 / 2) := by
    intro k
    have hmem : σ k ξ ∈ R.v288850 ξ := (hbij ξ w509855).mapsTo (mem_univ k)
    obtain ⟨-, hcont, hmaps⟩ := hσ k
    have hca : ContinuousAt (σ k) ξ := hcont.continuousAt (isOpen_ball.mem_nhds w509855)
    refine Filter.Eventually.and ?_ ?_
    · by_cases h1 : e (σ k ξ) = 1
      · have ht : Tendsto (σ k) (𝓝 ξ) (𝓝[R.Ω] (σ k ξ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hca, ?_⟩
          filter_upwards [isOpen_ball.mem_nhds w509855] with ζ hζ using (hmaps ζ hζ).1
        filter_upwards [ht (hV _ hmem h1)] with ζ hζ using fun _ => hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h1
    · by_cases h0 : e (σ k ξ) = 0
      · have hd : ContinuousAt (e ∘ σ k) ξ :=
          (he _ _ (hσ k)).continuousOn.continuousAt (isOpen_ball.mem_nhds w509855)
        have ht : Tendsto (e ∘ σ k) (𝓝 ξ) (𝓝 0) := by
          have := hd.tendsto; rwa [Function.comp_apply, h0] at this
        filter_upwards [ht (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with ζ hζ
        intro _; simpa using hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h0
  obtain ⟨δ, hδ, w855095⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 w000881)
  set δ' := min (min δ ρ) 1 with w472162
  have w164701 : 0 < δ' := lt_min (lt_min hδ hρ) one_pos
  set s := w142498 ξ
  have hs : 0 ≤ s := w584610 ξ
  set d := δ' ^ 2
  have hd : 0 < d := by positivity
  set M : ℝ := 1 + 2 * N + 2 * s
  have hM : 0 < M := by positivity
  set m₁ : ℝ := 1 / (2 + (1 + 2 * s) / d)
  set m₂ : ℝ := 1 / (4 * M + 1)
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  refine ⟨min (min 1 m₁) m₂, lt_min (lt_min one_pos hm₁) hm₂, fun w hw => ?_⟩
  have hc1 : min (min 1 m₁) m₂ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have w846707 : 0 ≤ ‖1 - e w‖ ^ 2 := by positivity
  have hP0 : 0 ≤ w142498 (R.p w) := w584610 _
  have ha0 : 0 ≤ w142498 (R.p w - ξ) := w584610 _
  have hP2 := w596067 (R.p w) ξ
  by_cases w965006 : δ' ≤ ‖R.p w - ξ‖
  · left
    refine w816097 hc1 w846707 hP0 ?_
    have w437290 : d ≤ w142498 (R.p w - ξ) :=
      (pow_le_pow_left₀ w164701.le w965006 2).trans (w612437 _)
    have h1 : 1 ≤ w142498 (R.p w - ξ) / d := (one_le_div hd).2 w437290
    have w036682 : m₁ * (1 + 2 * w142498 (R.p w - ξ) + 2 * s) ≤ w142498 (R.p w - ξ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : w142498 (R.p w - ξ) * ((1 + 2 * s) / d) = (1 + 2 * s) * (w142498 (R.p w - ξ) / d) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * s)]
    calc min (min 1 m₁) m₂ * (1 + w142498 (R.p w)) ≤ m₁ * (1 + 2 * w142498 (R.p w - ξ) + 2 * s) := by
          apply mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (by linarith) (by positivity) hm₁.le
      _ ≤ _ := w036682
  · rw [not_le] at w965006
    have w780382 : R.p w ∈ ball ξ δ := by
      rw [mem_ball, dist_eq_norm]; exact w965006.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have w322930 : R.p w ∈ ball ξ ρ := by
      rw [mem_ball, dist_eq_norm]; exact w965006.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hwf : w ∈ R.v288850 (R.p w) := ⟨hw, Set.mem_singleton _⟩
    obtain ⟨k, -, hk⟩ := (hbij _ w322930).surjOn hwf
    have hk' : σ k (R.p w) = w := hk
    have hmem : σ k ξ ∈ R.v288850 ξ := (hbij ξ w509855).mapsTo (mem_univ k)
    obtain ⟨hA, hB⟩ := w855095 (by rwa [mem_ball] at w780382) k
    rcases w254759 _ hmem with h0 | h1
    · left
      have w740289 : ‖e w‖ < 1 / 2 := by rw [← hk']; exact hB h0
      have w112245 : 1 / 2 ≤ ‖1 - e w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (e w); simp at this; linarith
      have ht : 1 / 4 ≤ ‖1 - e w‖ ^ 2 := by nlinarith
      have w752278 : ‖R.p w - ξ‖ ≤ 1 := w965006.le.trans (min_le_right _ _)
      have haN : w142498 (R.p w - ξ) ≤ N := by
        have := w375195 (R.p w - ξ)
        have : ‖R.p w - ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R.p w - ξ)]
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have w551916 : 1 + w142498 (R.p w) ≤ M := by simp only [M]; linarith
      unfold v455516
      rw [le_div_iff₀ (v138230 R e w)]
      have w672386 : min (min 1 m₁) m₂ ≤ m₂ := min_le_right _ _
      have w518990 : m₂ * (4 * M + 1) = 1 := by simp only [m₂]; field_simp
      have w585472 : m₂ ≤ 1 := by
        rw [show m₂ = 1 / (4 * M + 1) from rfl, div_le_one (by positivity)]; linarith
      calc min (min 1 m₁) m₂ * (1 + w142498 (R.p w) + ‖1 - e w‖ ^ 2)
          ≤ m₂ * (M + ‖1 - e w‖ ^ 2) := by
            apply mul_le_mul w672386 (by linarith) (by positivity) hm₂.le
        _ ≤ w142498 (R.p w - ξ) + ‖1 - e w‖ ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 w585472)]
    · right
      exact ⟨σ k ξ, hmem, h1, hk' ▸ hA h1⟩

private lemma w417380 (hS : w742713) {r : ℕ} {R : w166840 Y N} (hR : R.w169128)
    (ξ : Fin r → v506607 N) (e : Fin r → Y → ℂ) (he : ∀ j, R.w750543 (e j))
    (hdisj : ∀ j k w, w ∈ R.v288850 (ξ j) → e j w = 1 → w ∈ R.v288850 (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} (μ : ℕ) {j : Fin r} {w₀ : Y}
    (hw₀ : w₀ ∈ R.v288850 (ξ j)) (h1 : e j w₀ = 1) (w573381 : R.w593040 f w₀ μ) :
    ∃ K : ℝ, ∀ᶠ w in 𝓝[R.Ω] w₀, ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, v455516 R (ξ k) (e k) w ^ μ) := by
  classical
  obtain ⟨hp, -, -, -, -, w938110, -, -⟩ := hS N Y R hR
  have w211447 : w₀ ∈ R.Ω := hw₀.1
  have w899261 : R.p w₀ = ξ j := hw₀.2
  obtain ⟨w775528, w553929⟩ := w573381
  have w480655 : ∀ k, k ≠ j → 0 < v455516 R (ξ k) (e k) w₀ := by
    intro k hk
    unfold v455516
    refine div_pos ?_ (v138230 R (e k) w₀)
    rcases (add_nonneg (w584610 (R.p w₀ - ξ k)) (sq_nonneg ‖1 - e k w₀‖)).lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : w142498 (R.p w₀ - ξ k) = 0 := by
        have := w584610 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have ht : ‖1 - e k w₀‖ ^ 2 = 0 := by
        have := w584610 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have hpk : R.p w₀ = ξ k := by
        have := w612437 (R.p w₀ - ξ k)
        rw [ha] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (R.p w₀ - ξ k)]))
      have w789554 : e k w₀ = 1 := by
        have : ‖1 - e k w₀‖ = 0 := by simpa using ht
        exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
      exact hk (hdisj j k w₀ hw₀ h1 ⟨w211447, hpk⟩ w789554).symm
  have w077111 : ∀ᶠ w in 𝓝[R.Ω] w₀, ∀ k, k ≠ j → v455516 R (ξ k) (e k) w₀ / 2 < v455516 R (ξ k) (e k) w := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun w h => absurd hk h
    · have hc := (w313402 hS hR (ξ k) (he k)).continuousWithinAt w211447
      filter_upwards [hc.eventually_const_lt (half_lt_self (w480655 k hk))] with w hw using fun _ => hw
  have hden : ContinuousWithinAt (fun w => 1 + w142498 (R.p w) + ‖1 - e j w‖ ^ 2) R.Ω w₀ :=
    ((continuousOn_const.add (w086785.comp_continuousOn hp)).add
      (((continuousOn_const.sub (w938110 _ (he j))).norm).pow 2)).continuousWithinAt w211447
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = 1 + w142498 (R.p w₀) + ‖1 - e j w₀‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by have := v138230 R (e j) w₀; rw [w357003]; linarith
  have w417594 : ∀ᶠ w in 𝓝[R.Ω] w₀, 1 + w142498 (R.p w) + ‖1 - e j w‖ ^ 2 < M := by
    rw [w357003]; exact hden.eventually_lt_const (lt_add_one _)
  have w397415 : ∀ᶠ w in 𝓝[R.Ω] w₀, L w₀ - 1 < L w :=
    (hL.continuousWithinAt w211447).eventually_const_lt (sub_one_lt (L w₀))
  obtain ⟨E, w730890⟩ : ∃ E : ℝ, E = Real.exp (L w₀ - 1) := ⟨_, rfl⟩
  obtain ⟨B, w332491⟩ : ∃ B : ℝ, B = ∏ k ∈ Finset.univ.erase j, (v455516 R (ξ k) (e k) w₀ / 2) ^ μ := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [w332491]; exact Finset.prod_pos fun k hk => pow_pos (half_pos (w480655 k (Finset.ne_of_mem_erase hk))) μ
  have hE : 0 < E := by rw [w730890]; exact Real.exp_pos _
  refine ⟨w775528 ^ 2 * M ^ μ / (E * B), ?_⟩
  filter_upwards [w553929, w077111, w417594, w397415] with w hfv hw hD w635146
  rw [w899261] at hfv
  obtain ⟨q, w072005⟩ : ∃ q : ℝ, q = v455516 R (ξ j) (e j) w := ⟨_, rfl⟩
  have w190203 : 0 ≤ q := w072005 ▸ w622393 R (ξ j) (e j) w
  have hf2 : ‖f w‖ ^ 2 ≤ w775528 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfv 2
    calc ‖f w‖ ^ 2 ≤ (w775528 * ‖R.p w - ξ j‖ ^ μ) ^ 2 := this
      _ = w775528 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by ring
  have hnq : ‖R.p w - ξ j‖ ^ 2 ≤ M * q := by
    have w814094 : q * (1 + w142498 (R.p w) + ‖1 - e j w‖ ^ 2) = w142498 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
      rw [w072005, v455516]; field_simp [(v138230 R (e j) w).ne']
    calc ‖R.p w - ξ j‖ ^ 2 ≤ w142498 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
          have := w612437 (R.p w - ξ j); have := sq_nonneg ‖1 - e j w‖; linarith
      _ = q * (1 + w142498 (R.p w) + ‖1 - e j w‖ ^ 2) := w814094.symm
      _ ≤ q * M := mul_le_mul_of_nonneg_left hD.le w190203
      _ = M * q := mul_comm _ _
  have w728137 : q ^ μ * B ≤ ∏ k, v455516 R (ξ k) (e k) w ^ μ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), w072005, w332491]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (w072005 ▸ w190203) μ)
    exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (half_pos (w480655 k (Finset.ne_of_mem_erase ‹_›))).le μ)
      fun k hk => pow_le_pow_left₀ (half_pos (w480655 k (Finset.ne_of_mem_erase hk))).le
        (hw k (Finset.ne_of_mem_erase hk)).le μ
  have w354342 : E ≤ Real.exp (L w) := by rw [w730890]; exact Real.exp_le_exp.2 w635146.le
  have hP : E * (q ^ μ * B) ≤ Real.exp (L w) * ∏ k, v455516 R (ξ k) (e k) w ^ μ :=
    mul_le_mul w354342 w728137 (by positivity) (Real.exp_pos _).le
  have hK : 0 ≤ w775528 ^ 2 * M ^ μ / (E * B) := by positivity
  calc ‖f w‖ ^ 2 ≤ w775528 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := hf2
    _ ≤ w775528 ^ 2 * (M * q) ^ μ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnq μ) (sq_nonneg _)
    _ = w775528 ^ 2 * M ^ μ / (E * B) * (E * (q ^ μ * B)) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hK

theorem w743405 (hS : w742713) {N r : ℕ} {Y : Type} [TopologicalSpace Y] {R : w166840 Y N}
    (hR : R.w169128) (ξ : Fin r → v506607 N) (e : Fin r → Y → ℂ) (hξ : ∀ j, MvPolynomial.eval (ξ j) R.Δ ≠ 0)
    (he : ∀ j, R.w750543 (e j)) (w254759 : ∀ j, ∀ w ∈ R.v288850 (ξ j), e j w = 0 ∨ e j w = 1)
    (hdisj : ∀ j k w, w ∈ R.v288850 (ξ j) → e j w = 1 → w ∈ R.v288850 (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} {C₀ : ℝ}
    (hf : ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w)) (μ : ℕ)
    (w573381 : ∀ j, ∀ w ∈ R.v288850 (ξ j), e j w = 1 → R.w593040 f w μ) :
    ∃ C : ℝ, ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C * (Real.exp (L w) *
      ∏ j, ((w142498 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + w142498 (R.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
  classical
  have hloc : ∀ j w₀, w₀ ∈ R.v288850 (ξ j) ∧ e j w₀ = 1 → ∃ K : ℝ, ∃ V ∈ 𝓝[R.Ω] w₀, ∀ w ∈ V,
      ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, v455516 R (ξ k) (e k) w ^ μ) := by
    rintro j w₀ ⟨hw₀, h1⟩
    obtain ⟨K, hK⟩ := w417380 hS hR ξ e he hdisj hL μ hw₀ h1 (w573381 j w₀ hw₀ h1)
    exact ⟨K, _, hK, fun w hw => hw⟩
  choose! K V hV hKV using hloc
  have hcov : ∀ j, ∃ c > 0, ∀ w ∈ R.Ω, c ≤ v455516 R (ξ j) (e j) w ∨
      ∃ w₀ ∈ R.v288850 (ξ j), e j w₀ = 1 ∧ w ∈ V j w₀ := fun j =>
    w875142 hS hR (hξ j) (he j) (w254759 j) (V j) fun w₀ h1 h2 => hV j w₀ ⟨h1, h2⟩
  choose c hc0 hc using hcov
  have hfin : (⋃ j, K j '' R.v288850 (ξ j)).Finite := Set.finite_iUnion fun j => (hR.2.2.2 (ξ j)).image _
  obtain ⟨Kmax, w560526⟩ := hfin.bddAbove
  set cc := ∏ j, c j ^ μ
  have hcc : 0 < cc := Finset.prod_pos fun j _ => pow_pos (hc0 j) μ
  refine ⟨max (max C₀ 0 / cc) (max Kmax 0), fun w hw => ?_⟩
  change ‖f w‖ ^ 2 ≤ _ * (Real.exp (L w) * ∏ j, v455516 R (ξ j) (e j) w ^ μ)
  have w059498 : 0 ≤ Real.exp (L w) * ∏ j, v455516 R (ξ j) (e j) w ^ μ :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => pow_nonneg (w622393 _ _ _ _) μ)
  by_cases w264725 : ∀ j, c j ≤ v455516 R (ξ j) (e j) w
  · have w728137 : cc ≤ ∏ j, v455516 R (ξ j) (e j) w ^ μ :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hc0 j).le μ) fun j _ => pow_le_pow_left₀ (hc0 j).le (w264725 j) μ
    have w354342 : Real.exp (L w) ≤ (Real.exp (L w) * ∏ j, v455516 R (ξ j) (e j) w ^ μ) / cc := by
      rw [le_div_iff₀ hcc]; exact mul_le_mul_of_nonneg_left w728137 (Real.exp_pos _).le
    calc ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w) := hf w hw
      _ ≤ max C₀ 0 * Real.exp (L w) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₀ 0 * ((Real.exp (L w) * ∏ j, v455516 R (ξ j) (e j) w ^ μ) / cc) :=
          mul_le_mul_of_nonneg_left w354342 (le_max_right _ _)
      _ = max C₀ 0 / cc * (Real.exp (L w) * ∏ j, v455516 R (ξ j) (e j) w ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) w059498
  · rw [not_forall] at w264725
    obtain ⟨j, hj⟩ := w264725
    rcases hc j w hw with h | ⟨w₀, hw₀, h1, hwV⟩
    · exact absurd h hj
    · calc ‖f w‖ ^ 2 ≤ K j w₀ * (Real.exp (L w) * ∏ k, v455516 R (ξ k) (e k) w ^ μ) := hKV j w₀ ⟨hw₀, h1⟩ w hwV
        _ ≤ max Kmax 0 * (Real.exp (L w) * ∏ k, v455516 R (ξ k) (e k) w ^ μ) :=
            mul_le_mul_of_nonneg_right ((w560526 (mem_iUnion.2 ⟨j, mem_image_of_mem _ hw₀⟩)).trans
              (le_max_left _ _)) w059498
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) w059498

end w439130.w705092.Core.w410736
