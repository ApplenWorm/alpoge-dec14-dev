import P.M15912
import P.M59845
import P.M72897

set_option autoImplicit false
noncomputable section
namespace w228282.w375998
open Matrix Complex Filter Topology
open w230523 (w062698 w221971 w011396 w750543 w470615 w142498)

private theorem w153389 {ι : Type} : w011396 (0 : ι → ℤ) = 0 := by
  funext i; simp [w011396]

private theorem w177713 {ι : Type} (a b : ι → ℤ) : w011396 (a + b) = w011396 a + w011396 b := by
  funext i; simp [w011396]

variable {ι : Type} [Fintype ι]

private theorem w713831 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : w750543 E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    w062698 E q f (w230523.v015092 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * w142498 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.w536605 q w
  have w688553 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, w062698, w230523.v015092, h]
  have w450980 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => w688553 _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) w450980 (Set.mem_univ I)
  simpa [hg, w062698, w230523.v015092, w230523.w221971, Complex.exp_ne_zero] using hI

private theorem w653242 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : w750543 E J f) (q w : ι → ℝ) (h : ∀ n : ℕ, f ((1 / 2 ^ n : ℝ) • w + q) = 0) (t : ℝ) :
    f (t • w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    w062698 E q f (w230523.v015092 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * w142498 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.w536605 q w
  have w167635 : ∀ n : ℕ, g ((1 / 2 ^ n : ℝ) : ℂ) = 0 := by
    intro n
    simp only [hg, w062698, w230523.v015092, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rw [h n]
    simp
  have w450980 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / 2 ^ n : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ)) atTop (𝓝 0) := by
          have h2 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
          simpa [one_div, Function.comp_def] using h2
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall w167635)
  have w846707 : g (t : ℂ) = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) w450980 (Set.mem_univ _)
  simp only [hg, w062698, w230523.v015092, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at w846707
  simpa [w230523.w221971, Complex.exp_ne_zero] using w846707

variable [DecidableEq ι]

private theorem w340284 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) (hN : 0 < N) (hL : ∀ a : ι → ℤ, N • a ∈ L)
    (hf : w750543 E J f) (hz : ∀ n : ℕ, ∀ a ∈ L, f ((1 / 2 ^ n : ℝ) • w + w011396 a) = 0) :
    ∃ W ∈ w470615 J w, ∀ x ∈ W, f x = 0 := by
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | w ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + w011396 a) = 0}
  have w706694 : Submodule.span ℝ {w} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact w653242 hf (w011396 a) w (fun n => hz n a ha) c
  obtain ⟨U, w600352, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, w706694⟩
  have w609506 : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have w513829 : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left w600352.1, fun v w573381 a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 w573381
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := w713831 hf (u + w011396 a) u' fun t => by
        rw [← add_assoc]
        exact w600352.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + w011396 a = J *ᵥ u' + (u + w011396 a) by abel]
    exact w609506 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases w230523.w701404 ι U L N hN hL with w775088 | ⟨v, hvU, w573381⟩
  · refine ⟨U, ⟨w775088, w513829, w600352.1⟩, fun x hx => ?_⟩
    simpa [w153389] using w600352.2 x hx 0 L.zero_mem
  · exfalso
    let S : Set (ι → ℝ) := {x | ∃ u ∈ U, ∃ a ∈ L, x = u + w011396 a}
    have hS : ∀ x ∈ closure S, f x = 0 := by
      have hsub : S ⊆ f ⁻¹' {0} := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        exact w600352.2 u hu a ha
      exact fun x hx => closure_minimal hsub (isClosed_singleton.preimage hf.cont) hx
    have w081924 : ∀ y ∈ S, ∀ x ∈ closure S, x + y ∈ closure S := by
      rintro _ ⟨u, hu, a, ha, rfl⟩ x hx
      refine map_mem_closure (f := fun x => x + (u + w011396 a)) (by fun_prop) hx ?_
      rintro _ ⟨u', hu', a', ha', rfl⟩
      refine ⟨u' + u, U.add_mem hu' hu, a' + a, L.add_mem ha' ha, ?_⟩
      simp only [w177713]
      abel
    let V := U ⊔ Submodule.span ℝ {v}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left w600352.1, fun x hx a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (w081924 _ ⟨u, hu, a, ha, rfl⟩ _ (w573381 c))
      rwa [show c • v + (u + w011396 a) = u + c • v + w011396 a by abel] at this
    exact hvU (w609506 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

private def w769182 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (w : ι → ℝ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + w011396 a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j hj a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j hj a ha, hζ j hj a ha, add_zero]
  zero_mem' := by
    intro j _ a ha
    simp
  smul_mem' := by
    intro c ξ hξ j hj a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hξ j hj a ha, mul_zero]

private lemma w128294 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (w : ι → ℝ) (n : ℕ) :
    w769182 r f L w (n + 1) ≤ w769182 r f L w n := by
  intro ξ hξ j hj a ha
  have hj2 : |2 * j| ≤ 2 ^ (n + 1) := by
    rw [abs_mul, pow_succ]
    have : |(2 : ℤ)| = 2 := by norm_num
    rw [this]
    linarith
  have h := hξ (2 * j) hj2 a ha
  have w167635 : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [w167635] at h
  exact h

theorem w162502 : w228282.w642562.w239012 := by
  intro ι _ _ E J r f L N w W hN hL hf hW hξ
  set V := w769182 r f L w
  have hanti : Antitone V := antitone_nat_of_succ_le (w128294 r f L w)
  have w713276 : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, w218222, w270489⟩ := hξ n
    have hmem : ξ ∈ V n := w270489
    rw [h, Submodule.mem_bot] at hmem
    exact w218222 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have w264725 : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, w276298, w218222⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (w713276 n₀)
  have hF : w750543 E J fun p => ∑ i, ξ i * f i p := (w230523.w039942 ι E J).2.2 r ξ f hf
  have hz : ∀ n : ℕ, ∀ a ∈ L, (fun p => ∑ i, ξ i * f i p) ((1 / 2 ^ n : ℝ) • w + w011396 a) = 0 := by
    intro n a ha
    have h1 : |(1 : ℤ)| ≤ 2 ^ n := by
      rw [abs_one]; exact one_le_pow₀ (by norm_num)
    have := w264725 n w276298 1 h1 a ha
    simpa using this
  obtain ⟨W', hW', w579418⟩ := w340284 L N w hN hL hF hz
  exact ⟨ξ, w218222, fun x hx => w579418 x (hW.2 hW' hx)⟩

end w228282.w375998
