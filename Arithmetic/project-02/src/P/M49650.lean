import P.M83199
import P.M18117

open MvPolynomial Matrix Filter Topology MeasureTheory

namespace w439130.w705092.w151119.w438592.w643926.w857697

private lemma w310208 {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (t : ℂ) (v : Fin 3 → ℂ) : eval (t • v) p = t ^ n * eval v p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = n := by
    by_contra w713276
    exact (mem_support_iff.mp hd) (hp.coeff_eq_zero (d := d) (fun h' => w713276 (by rw [← h']; rfl)))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    w795580]
  ring

private lemma w562314 {G : w042895 ℂ} {δ : ℕ} (hG : G.IsHomogeneous δ) (t : ℂ) (w : Fin 3 → ℂ) :
    w466165 G (t • w) = t ^ (δ - 1) • w466165 G w := by
  funext k
  simp [w466165, w310208 hG.pderiv]

private lemma w367504 {G : w042895 ℂ} {δ : ℕ} (hδ : 3 ≤ δ) (hG : G.IsHomogeneous δ) :
    w466165 G (0 : Fin 3 → ℂ) = 0 := by
  have h := w562314 hG 0 0
  rw [zero_smul, zero_pow (by omega), zero_smul] at h
  exact h

private lemma w063769 {G : w042895 ℂ} {δ : ℕ} (hG : G.IsHomogeneous δ) {m : ℝ}
    (w564680 : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖w466165 G w‖)
    {w : Fin 3 → ℂ} (hw : w ≠ 0) (hwG : eval w G = 0) : ‖w‖ ^ (δ - 1) * m ≤ ‖w466165 G w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set t : ℂ := ((‖w‖ : ℝ) : ℂ)⁻¹ with ht
  have w147913 : ‖t‖ = ‖w‖⁻¹ := by simp [ht]
  have hu : ‖t • w‖ = 1 := by rw [norm_smul, w147913, inv_mul_cancel₀ hn.ne']
  have huG : eval (t • w) G = 0 := by rw [w310208 hG, hwG, mul_zero]
  have hg := w564680 _ hu huG
  rw [w562314 hG, norm_smul, norm_pow, w147913] at hg
  calc ‖w‖ ^ (δ - 1) * m ≤ ‖w‖ ^ (δ - 1) * (‖w‖⁻¹ ^ (δ - 1) * ‖w466165 G w‖) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = ‖w466165 G w‖ := by
        rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma w260615 {W : ℂ → Fin 3 → ℂ} {s : ℂ} (hW : DifferentiableAt ℂ W s)
    (p : MvPolynomial (Fin 3) ℂ) : DifferentiableAt ℂ (fun t => eval (W t) p) s := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (differentiableAt_pi.1 hW i)

private lemma w570350 {U V : ℂ → Fin 3 → ℂ} {s : ℂ} (hU : DifferentiableAt ℂ U s)
    (hV : DifferentiableAt ℂ V s) (k : Fin 3) : DifferentiableAt ℂ (fun t => (U t ⨯₃ V t) k) s := by
  have hu := differentiableAt_pi.1 hU
  have w573381 := differentiableAt_pi.1 hV
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  have w586492 := w573381 0; have g1 := w573381 1; have g2 := w573381 2
  fin_cases k <;> simp [cross_apply] <;> fun_prop

private lemma w861644 : IsConnected {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} := by
  have : {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ioo 0 1 ×ˢ Set.univ) := by
    ext s
    constructor
    · rintro ⟨hs0, hs1⟩
      exact ⟨(‖s‖, s.arg), ⟨⟨norm_pos_iff.2 hs0, hs1⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I s⟩
    · rintro ⟨p, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [Complex.exp_ne_zero, h0.ne']
      · simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, h1]
  rw [this]
  exact ((isConnected_Ioo (by norm_num)).prod isConnected_univ).image _ (by fun_prop)

private lemma w277463 (a b : ℂ) (u v : Fin 3 → ℂ) :
    (a • u) ⨯₃ (a • v + b • u) = (a ^ 2) • (u ⨯₃ v) := by
  ext k
  fin_cases k <;> simp [cross_apply] <;> ring

private lemma w604833 {F : ℂ → ℂ} {S : Set ℂ}
    (hF : ∀ t ∈ S, DifferentiableAt ℂ F t) {c : ℂ} (C : ℝ)
    (hc : ∀ᶠ t in 𝓝[≠] c, t ∈ S ∧ ‖F t‖ ≤ C) :
    DifferentiableAt ℂ (fun s => limUnder (𝓝[≠] s) F) c := by
  have hlim : ∀ t ∈ S, limUnder (𝓝[≠] t) F = F t := fun t ht =>
    ((hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  set V : Set ℂ := {t | t ≠ c → t ∈ S ∧ ‖F t‖ ≤ C}
  have hV : V ∈ 𝓝 c := by
    rw [eventually_nhdsWithin_iff] at hc
    exact hc
  have hd : DifferentiableOn ℂ F (V \ {c}) := fun t ht =>
    (hF t (ht.1 ht.2).1).differentiableWithinAt
  have hb : BddAbove (norm ∘ F '' (V \ {c})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (ht.1 ht.2).2
  have hu := (Complex.differentiableOn_update_limUnder_of_bddAbove hV hd hb).differentiableAt hV
  refine hu.congr_of_eventuallyEq ?_
  filter_upwards [hV] with t ht
  by_cases htc : t = c
  · subst htc; simp
  · rw [Function.update_of_ne htc, hlim t (ht htc).1]

private lemma w770948 {F : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hF : ∀ t ∈ S, DifferentiableAt ℂ F t) {c : ℂ} (hc : c ∈ S) :
    DifferentiableAt ℂ (fun s => limUnder (𝓝[≠] s) F) c := by
  refine (hF c hc).congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds hc] with t ht
  exact ((hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem w045383 (δ : ℕ) (hδ : 3 ≤ δ) (G : w042895 ℂ) (hG : G.IsHomogeneous δ) (w391614 : w209013 G)
    (m : ℝ) (hm : 0 < m) (w564680 : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖w466165 G w‖)
    (W : ℂ → Fin 3 → ℂ) (hW : DifferentiableOn ℂ W {s | s ≠ 0 ∧ ‖s‖ < 1})
    (w541321 : ∀ s, s ≠ 0 → ‖s‖ < 1 → eval (W s) G = 0) (w339715 : ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ W s ≠ 0)
    (i : Fin 3) (σ₀ : ℂ)
    (w031074 : ∀ s, s ≠ 0 → ‖s‖ < 1 → ∀ j k, (W s ⨯₃ deriv W s) j * W s i ^ (δ - 3) * w466165 G (W s) k =
      (W s ⨯₃ deriv W s) k * W s i ^ (δ - 3) * w466165 G (W s) j)
    (j : Fin 3) (hlim : Tendsto (fun s => (W s ⨯₃ deriv W s) j * W s i ^ (δ - 3) / w466165 G (W s) j)
      (𝓝[≠] 0) (𝓝 σ₀))
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h {s | s ≠ 0 ∧ ‖s‖ < 1})
    (w767044 : ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ h s ≠ 0)
    (hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 → h s ≠ 0 → h t ≠ 0 →
      W s ≠ 0 → W t ≠ 0 → W s ⨯₃ W t = 0 → s = t)
    (w035544 : w271827) :
    Real.pi * (1 / 20) ^ 2 * ‖σ₀‖ ^ 2 * m ^ 2 ≤ 100 * δ := by
  classical
  rcases eq_or_ne σ₀ 0 with hσ | hσ
  · simp only [hσ, norm_zero]
    norm_num
  set w457415 : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ < 1} with w914324
  have w267316 : IsOpen w457415 := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have w869340 : AnalyticOnNhd ℂ W w457415 := hW.analyticOnNhd w267316
  have w130281 : AnalyticOnNhd ℂ h w457415 := hh.analyticOnNhd w267316
  have w994478 : AnalyticOnNhd ℂ (deriv W) w457415 := w869340.deriv
  set P : Fin 3 → ℂ → ℂ := fun k s => (W s ⨯₃ deriv W s) k * W s i ^ (δ - 3) with hP
  set Q : Fin 3 → ℂ → ℂ := fun k s => w466165 G (W s) k with hQ
  set F : ℂ → ℂ := fun s => if hs : ∃ k, Q k s ≠ 0 then P hs.choose s / Q hs.choose s else 0 with w517647
  have hF : ∀ s ∈ w457415, ∀ k, Q k s ≠ 0 → F s = P k s / Q k s := by
    intro s hs k hk
    have hex : ∃ k, Q k s ≠ 0 := ⟨k, hk⟩
    simp only [w517647, hex, ↓reduceDIte]
    have h1 := w031074 s hs.1 hs.2 hex.choose k
    rw [div_eq_div_iff hex.choose_spec hk]
    simpa [hP, hQ] using h1
  have hQW : ∀ s ∈ w457415, W s ≠ 0 → ∃ k, Q k s ≠ 0 := by
    intro s hs hWs
    by_contra hc
    simp only [not_exists, not_not] at hc
    have h1 := w063769 hG w564680 hWs (w541321 s hs.1 hs.2)
    have h2 : w466165 G (W s) = 0 := funext hc
    rw [h2, norm_zero] at h1
    have : 0 < ‖W s‖ ^ (δ - 1) * m := by have := norm_pos_iff.2 hWs; positivity
    linarith
  have w307765 : ∀ s k, W s = 0 → Q k s = 0 := by
    intro s k hs
    simp [hQ, hs, w367504 hδ hG]
  have w018295 : ∀ s ∈ w457415, W s ≠ 0 → ∀ k, P k s = F s * Q k s := by
    intro s hs hWs k
    by_cases hk : Q k s = 0
    · obtain ⟨w450000, w532320⟩ := hQW s hs hWs
      have h1 := w031074 s hs.1 hs.2 k w450000
      have : P k s * Q w450000 s = 0 := by
        have w860464 : P k s * Q w450000 s = P w450000 s * Q k s := h1
        rw [w860464, hk, mul_zero]
      rw [hk, mul_zero]
      exact (mul_eq_zero.1 this).resolve_right w532320
    · rw [hF s hs k hk, div_mul_cancel₀ _ hk]
  have w426999 : ∀ s ∈ w457415, W s ≠ 0 →
      ‖F s‖ ^ 2 ≤ (‖W s ⨯₃ deriv W s‖ ^ 2 / ‖W s‖ ^ 4) / m ^ 2 := by
    intro s hs hWs
    have hn : 0 < ‖W s‖ := norm_pos_iff.2 hWs
    have w398051 := w063769 hG w564680 hWs (w541321 s hs.1 hs.2)
    have w773064 : ‖fun k => P k s‖ ≤ ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      simp only [hP, norm_mul, norm_pow]
      exact mul_le_mul (norm_le_pi_norm _ k)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) _) (by positivity) (by positivity)
    have w887421 : (fun k => P k s) = F s • w466165 G (W s) :=
      funext fun k => by simp [w018295 s hs hWs k, hQ]
    rw [w887421, norm_smul] at w773064
    have hpos : 0 < ‖W s‖ ^ (δ - 3) := by positivity
    have key : ‖F s‖ * (‖W s‖ ^ 2 * m) ≤ ‖W s ⨯₃ deriv W s‖ := by
      have h1 : ‖F s‖ * (‖W s‖ ^ (δ - 1) * m) ≤ ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) :=
        (mul_le_mul_of_nonneg_left w398051 (norm_nonneg _)).trans w773064
      have he : ‖W s‖ ^ (δ - 1) = ‖W s‖ ^ 2 * ‖W s‖ ^ (δ - 3) := by
        rw [← pow_add]; congr 1; omega
      rw [he] at h1
      have h2 : ‖F s‖ * (‖W s‖ ^ 2 * m) * ‖W s‖ ^ (δ - 3) ≤
          ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) := by
        calc _ = ‖F s‖ * (‖W s‖ ^ 2 * ‖W s‖ ^ (δ - 3) * m) := by ring
          _ ≤ _ := h1
      exact le_of_mul_le_mul_right h2 hpos
    have hd : 0 < ‖W s‖ ^ 2 * m := by positivity
    have w203289 : ‖F s‖ ≤ ‖W s ⨯₃ deriv W s‖ / (‖W s‖ ^ 2 * m) := (le_div_iff₀ hd).2 key
    calc ‖F s‖ ^ 2 ≤ (‖W s ⨯₃ deriv W s‖ / (‖W s‖ ^ 2 * m)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) w203289 2
      _ = _ := by field_simp
  set S : Set ℂ := {s | s ∈ w457415 ∧ W s ≠ 0} with hS
  have w292511 : IsOpen S :=
    hW.continuousOn.isOpen_inter_preimage w267316 (isOpen_compl_singleton (x := (0 : Fin 3 → ℂ)))
  have w995398 : ∀ t ∈ S, DifferentiableAt ℂ F t := by
    intro t ht
    obtain ⟨k, hk⟩ := hQW t ht.1 ht.2
    have w448513 : DifferentiableAt ℂ W t := (w869340 t ht.1).differentiableAt
    have w577541 : DifferentiableAt ℂ (deriv W) t := (w994478 t ht.1).differentiableAt
    have w513159 : DifferentiableAt ℂ (P k) t :=
      (w570350 w448513 w577541 k).mul ((differentiableAt_pi.1 w448513 i).pow _)
    have w308868 : DifferentiableAt ℂ (Q k) t := by
      simp only [hQ, w466165]
      exact w260615 w448513 _
    refine (w513159.div w308868 hk).congr_of_eventuallyEq ?_
    filter_upwards [w267316.mem_nhds ht.1, w308868.continuousAt.eventually_ne hk] with u hu w396826
    exact hF u hu k w396826
  set w863139 : ℂ → ℂ := fun s => limUnder (𝓝[≠] s) F with w261015
  have w215382 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w457415 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs1
    exact ⟨hs, by simpa using hs1⟩
  have w183632 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P j s / Q j s ≠ 0 := hlim.eventually_ne hσ
  have w705575 : Tendsto F (𝓝[≠] 0) (𝓝 σ₀) := by
    refine hlim.congr' ?_
    filter_upwards [w215382, w183632] with s hs hn
    have hq : Q j s ≠ 0 := fun h0 => hn (by rw [h0, div_zero])
    exact (hF s hs j hq).symm
  have w999842 : w863139 0 = σ₀ := w705575.limUnder_eq
  have w176391 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ S ∧ ‖F t‖ ≤ ‖σ₀‖ + 1 := by
    filter_upwards [w215382, w183632, w705575.eventually (Metric.closedBall_mem_nhds σ₀ one_pos)]
      with t ht hn hb
    have hq : Q j t ≠ 0 := fun h0 => hn (by rw [h0, div_zero])
    refine ⟨⟨ht, fun hw => hq (w307765 t j hw)⟩, ?_⟩
    rw [dist_eq_norm] at hb
    have := norm_sub_norm_le (F t) σ₀
    linarith
  have w845405 : ∀ s1 ∈ w457415, W s1 = 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] s1, t ∈ S ∧ ‖F t‖ ≤ C := by
    intro s1 hs1 _
    have hnot : ¬ ∀ᶠ z in 𝓝 s1, W z = 0 := by
      intro w000881
      obtain ⟨s, hs0, w497691, hWs⟩ := w339715
      exact hWs (w869340.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        w861644.isPreconnected hs1 w000881 ⟨hs0, w497691⟩)
    obtain ⟨n, g, hg, hg0, w948687⟩ := (w869340 s1 hs1).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnot
    have w197245 : ∀ᶠ z in 𝓝 s1, deriv W z =
        (z - s1) ^ n • deriv g z + ((n : ℂ) * (z - s1) ^ (n - 1) * 1) • g z := by
      filter_upwards [w948687.eventually_nhds, hg.eventually_analyticAt] with z hz w101753
      have hd := (((hasDerivAt_id' z).sub_const s1).pow n).smul w101753.differentiableAt.hasDerivAt
      exact (hd.congr_of_eventuallyEq hz).deriv
    set L : ℂ → ℝ := fun z => ‖g z ⨯₃ deriv g z‖ ^ 2 / ‖g z‖ ^ 4 with hL
    have hLc : ContinuousAt L s1 := by
      have hgd := hg.differentiableAt
      have w800060 := hg.deriv.differentiableAt
      have hc : ContinuousAt (fun z => g z ⨯₃ deriv g z) s1 :=
        (differentiableAt_pi.2 fun k => w570350 hgd w800060 k).continuousAt
      exact ((hc.norm.pow 2).div (hgd.continuousAt.norm.pow 4)
        (pow_ne_zero _ (norm_ne_zero_iff.2 hg0)))
    have w836084 : ∀ᶠ z in 𝓝 s1, L z < L s1 + 1 :=
      hLc.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨(L s1 + 1) / m ^ 2 + 1, ?_⟩
    have hopen : ∀ᶠ z in 𝓝[≠] s1, z ∈ w457415 := nhdsWithin_le_nhds (w267316.mem_nhds hs1)
    filter_upwards [self_mem_nhdsWithin, hopen, nhdsWithin_le_nhds w948687, nhdsWithin_le_nhds w197245,
      nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0), nhdsWithin_le_nhds w836084]
      with z hz w201816 w937041 w441784 w101753 w917961
    have ha : (z - s1) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
    have w600579 : W z ≠ 0 := by rw [w937041]; exact smul_ne_zero ha w101753
    refine ⟨⟨w201816, w600579⟩, ?_⟩
    have w605702 : ‖W z ⨯₃ deriv W z‖ ^ 2 / ‖W z‖ ^ 4 = L z := by
      rw [w441784, w937041, w277463]
      have hna : ‖(z - s1) ^ n‖ ≠ 0 := norm_ne_zero_iff.2 ha
      simp only [hL, norm_smul, norm_pow] at hna ⊢
      field_simp
    have hb := w426999 z w201816 w600579
    rw [w605702] at hb
    have hb2 : ‖F z‖ ^ 2 ≤ (L s1 + 1) / m ^ 2 :=
      hb.trans (div_le_div_of_nonneg_right w917961.le (by positivity))
    nlinarith [sq_nonneg (‖F z‖ - 1)]
  have w416681 : DifferentiableOn ℂ w863139 (Metric.ball 0 (1 / 20)) := by
    intro s hs
    have hs1 : ‖s‖ < 1 := by
      have : ‖s‖ < 1 / 20 := by simpa using hs
      linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h0 : s = 0
    · subst h0
      exact w604833 w995398 _ w176391
    by_cases hWs : W s = 0
    · obtain ⟨C, hC⟩ := w845405 s ⟨h0, hs1⟩ hWs
      exact w604833 w995398 C hC
    · exact w770948 w292511 w995398 ⟨⟨h0, hs1⟩, hWs⟩
  set U : Set ℂ := {s | s ∈ S ∧ ‖s‖ < 1 / 20 ∧ h s ≠ 0} with hU
  have hUopen : IsOpen U := by
    have h1 : IsOpen (S ∩ Metric.ball (0 : ℂ) (1 / 20)) := w292511.inter Metric.isOpen_ball
    have h2 := (hh.continuousOn.mono (fun s (hs : s ∈ S ∩ Metric.ball (0 : ℂ) (1 / 20)) => hs.1.1)
      ).isOpen_inter_preimage h1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h2 using 1
    ext s
    simp only [hU, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    tauto
  have w532567 : volume (Metric.ball (0 : ℂ) (1 / 20) \ U) = 0 := by
    have w673740 : (W ⁻¹' {0} ∩ w457415).Countable := by
      obtain ⟨s, hs0, hs1, hWs⟩ := w339715
      have := w869340.preimage_zero_mem_codiscreteWithin hWs ⟨hs0, hs1⟩ w861644
      rw [Set.preimage_compl] at this
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin this)
    have hch : (h ⁻¹' {0} ∩ w457415).Countable := by
      obtain ⟨s, hs0, hs1, w136683⟩ := w767044
      have := w130281.preimage_zero_mem_codiscreteWithin w136683 ⟨hs0, hs1⟩ w861644
      rw [Set.preimage_compl] at this
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin this)
    have hsub : Metric.ball (0 : ℂ) (1 / 20) \ U ⊆ {0} ∪ (W ⁻¹' {0} ∩ w457415) ∪ (h ⁻¹' {0} ∩ w457415) := by
      rintro s ⟨hs, hsU⟩
      have hs' : ‖s‖ < 1 / 20 := by simpa using hs
      by_cases h0 : s = 0
      · exact Or.inl (Or.inl h0)
      have hD : s ∈ w457415 := ⟨h0, by linarith⟩
      by_cases hWs : W s = 0
      · exact Or.inl (Or.inr ⟨hWs, hD⟩)
      by_cases w136683 : h s = 0
      · exact Or.inr ⟨w136683, hD⟩
      exact absurd ⟨⟨hD, hWs⟩, hs', w136683⟩ hsU
    exact measure_mono_null hsub
      ((((Set.countable_singleton (0 : ℂ)).union w673740).union hch).measure_zero volume)
  have hA := w035544 δ G U W (by omega) hG w391614 hUopen (hW.mono fun s hs => hs.1.1) (by
    intro s hs
    refine ⟨w541321 s hs.1.1.1 hs.1.1.2, hs.1.2, fun s' hs' hc => ?_⟩
    exact hinj s s' hs.1.1.1 hs.2.1 hs'.1.1.1 hs'.2.1 hs.2.2 hs'.2.2 hs.1.2 hs'.1.2 hc)
  have h1 := w153578.w295495 (f := w863139) (r := 1 / 20) (by norm_num) w416681
  rw [w999842] at h1
  have h2 : ∫⁻ s in Metric.ball (0 : ℂ) (1 / 20), ENNReal.ofReal (‖w863139 s‖ ^ 2) ≤
      ∫⁻ s in U, ENNReal.ofReal (‖w863139 s‖ ^ 2) := by
    calc _ ≤ ∫⁻ s in U ∪ (Metric.ball (0 : ℂ) (1 / 20) \ U), ENNReal.ofReal (‖w863139 s‖ ^ 2) :=
          lintegral_mono_set fun s hs => by
            by_cases hsU : s ∈ U
            · exact Or.inl hsU
            · exact Or.inr ⟨hs, hsU⟩
      _ ≤ _ := lintegral_union_le _ _ _
      _ = _ := by rw [setLIntegral_measure_zero _ _ w532567, add_zero]
  have h3 : ∫⁻ s in U, ENNReal.ofReal (‖w863139 s‖ ^ 2) ≤ ∫⁻ s in U,
      ENNReal.ofReal (‖W s ⨯₃ deriv W s‖ ^ 2 / ‖W s‖ ^ 4) * ENNReal.ofReal (1 / m ^ 2) := by
    refine setLIntegral_mono' hUopen.measurableSet fun s hs => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have w220374 : w863139 s = F s :=
      ((w995398 s hs.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
    rw [w220374, ← div_eq_mul_one_div]
    exact w426999 s hs.1.1 hs.1.2
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h3
  have h4 := h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_right hA zero_le)))
  have h5 : (100 * (δ : ENNReal)) * ENNReal.ofReal (1 / m ^ 2) =
      ENNReal.ofReal (100 * δ * (1 / m ^ 2)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h5, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have w304552 : 0 < m ^ 2 := by positivity
  calc Real.pi * (1 / 20) ^ 2 * ‖σ₀‖ ^ 2 * m ^ 2 ≤ 100 * δ * (1 / m ^ 2) * m ^ 2 :=
        mul_le_mul_of_nonneg_right h4 w304552.le
    _ = 100 * δ := by field_simp

end w439130.w705092.w151119.w438592.w643926.w857697
