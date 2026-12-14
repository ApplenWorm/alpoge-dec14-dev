import P.M96740
import P.M90888
import P.M48445

noncomputable section

open Set Filter Topology Metric Polynomial Complex
open scoped Real

namespace w439130.w705092.w823593

private lemma w384922 {d : ℕ} {c y : Fin d → ℂ} (h : v730958 c = ∏ i, (X - C (y i)))
    (i : Fin d) : ‖y i‖ ≤ 1 + ∑ j, ‖c j‖ := by
  have w432456 : (y i) ^ d + ∑ j : Fin d, c j * (y i) ^ (j : ℕ) = 0 := by
    have := congrArg (eval (y i)) h
    simp only [v730958, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      eval_prod, eval_sub] at this
    rw [this]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hsum : 0 ≤ ∑ j, ‖c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hy : ‖y i‖ ≤ 1
  · linarith
  push Not at hy
  have hd : 0 < d := Fin.pos i
  have w462571 : ‖y i‖ ^ d ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    have e : (y i) ^ d = -∑ j : Fin d, c j * (y i) ^ (j : ℕ) := eq_neg_of_add_eq_zero_left w432456
    rw [← norm_pow, e, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    · exact hy.le
    · omega
  have hpos : 0 < ‖y i‖ ^ (d - 1) := by positivity
  have : ‖y i‖ * ‖y i‖ ^ (d - 1) ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    rwa [← pow_succ', Nat.sub_add_cancel hd]
  linarith [le_of_mul_le_mul_right this hpos]

theorem w608674 : w428798 := by
  intro w266954 d b hb hsep
  obtain ⟨-, -, ⟨v, w573381, w447543⟩, -, -⟩ := w266954 d 0
  have w951134 : ∀ b₁ b₂ : Fin d → ℂ, v730958 b₁ = v730958 b₂ → b₁ = b₂ :=
    fun b₁ b₂ h => (w266954 d b₂).2.2.2.1 b₁ h
  have w000881 : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ b s ∧ ‖b s‖ < ‖b 0‖ + 1 ∧
      (s ∈ ({0}ᶜ : Set ℂ) → (v730958 (b s)).Separable) :=
    (hb.eventually_analyticAt.mono fun s hs => hs.differentiableAt).and
      ((hb.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and
        (eventually_nhdsWithin_iff.1 hsep))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 w000881
  set Ω : Set ℂ := {w : ℂ | w.re < Real.log r} with w960449
  have w448214 : IsOpen Ω := isOpen_lt continuous_re continuous_const
  have w214777 : Convex ℝ Ω := convex_halfSpace_re_lt _
  have w728734 : ∀ w ∈ Ω, exp w ∈ ball (0 : ℂ) r ∧ exp w ≠ 0 := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hw
      _ = r := Real.exp_log hr
  set c : ℂ → Fin d → ℂ := fun w => b (exp w) with w839225
  have hcd : ∀ w ∈ Ω, DifferentiableAt ℂ c w :=
    fun w hw => (hball _ (w728734 w hw).1).1.comp w differentiableAt_exp
  have w687233 : ∀ w ∈ Ω, (v730958 (c w)).Separable :=
    fun w hw => (hball _ (w728734 w hw).1).2.2 (w728734 w hw).2
  obtain ⟨F, hFc, hF⟩ := w072589.w493685 w266954 w214777 w448214
    (fun w hw => (hcd w hw).continuousAt.continuousWithinAt) w687233
  have hinj : ∀ w ∈ Ω, Function.Injective (F w) := by
    intro w hw i j hij
    have hnd := nodup_roots (w687233 w hw)
    have e : Multiset.map (fun i => X - C (F w i)) Finset.univ.val =
        (Multiset.map (F w) Finset.univ.val).map (fun a => X - C a) := by
      rw [Multiset.map_map]
      rfl
    rw [hF w hw, Finset.prod_eq_multiset_prod, e, roots_multiset_prod_X_sub_C] at hnd
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnd i (by simp) j (by simp) hij
  have w995398 : ∀ w ∈ Ω, DifferentiableAt ℂ F w := fun w hw =>
    w412168.w337626 (hcd w hw) (hFc.continuousAt (w448214.mem_nhds hw))
      (Filter.eventually_of_mem (w448214.mem_nhds hw) fun w' hw' => hF w' hw') (hinj w hw)
  have hshift : ∀ (w : ℂ) (z : ℂ), z.re = 0 → w ∈ Ω → w + z ∈ Ω := by
    intro w z hz hw
    simpa [w960449, hz] using hw
  obtain ⟨σ, hσ⟩ := w072589.w030109 w214777.isPreconnected hFc
    (G := fun w => F (w + 2 * π * I))
    (hFc.comp (continuousOn_id.add continuousOn_const)
      fun w hw => hshift w _ (by simp) hw) w687233 hF
    (fun w hw => by
      have e : c w = c (w + 2 * π * I) := by simp only [w839225, exp_periodic w]
      rw [e]
      exact hF _ (hshift w _ (by simp) hw))
  set N := Fintype.card (Equiv.Perm (Fin d)) with w902749
  have hN : 0 < N := Fintype.card_pos
  have w124770 : σ ^ N = 1 := pow_card_eq_one
  have w453135 : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (2 * π * I)) = F w ∘ ⇑(σ ^ n) := by
    intro n
    induction n with
    | zero => intro w hw; simp
    | succ n ih =>
      intro w hw
      have hmem : w + n * (2 * π * I) ∈ Ω := hshift w _ (by simp) hw
      have e : w + ((n + 1 : ℕ) : ℂ) * (2 * π * I) = w + n * (2 * π * I) + 2 * π * I := by
        push_cast; ring
      rw [e, hσ _ hmem, ih w hw, pow_succ, Equiv.Perm.coe_mul, Function.comp_assoc]
  have hpos : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (N * (2 * π * I))) = F w := by
    intro n w hw
    have := w453135 (n * N) w hw
    rw [pow_mul', w124770, one_pow, Equiv.Perm.coe_one, Function.comp_id] at this
    rw [← this]
    congr 1
    push_cast
    ring
  have hper : ∀ w ∈ Ω, ∀ k : ℤ, w + k * (N * (2 * π * I)) ∈ Ω →
      F (w + k * (N * (2 * π * I))) = F w := by
    intro w hw k hk
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact_mod_cast hpos n w hw
    · have := hpos n _ hk
      rw [show w + ((-(n : ℤ) : ℤ) : ℂ) * (N * (2 * π * I)) + n * (N * (2 * π * I)) = w by
        push_cast; ring] at this
      exact this.symm
  set ρ := Real.exp (Real.log r / N) with w782590
  have hρ : 0 < ρ := Real.exp_pos _
  have w271105 : (0 : ℝ) < N := by exact_mod_cast hN
  have w976304 : ∀ ℓ : ℂ, ‖exp ℓ‖ < ρ → (N : ℂ) * ℓ ∈ Ω := by
    intro ℓ h
    rw [norm_exp, w782590, Real.exp_lt_exp, lt_div_iff₀ w271105] at h
    simp only [w960449, mem_ofPred_eq, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    linarith
  set Y : ℂ → Fin d → ℂ := fun s => F (N * log s) with w850221
  have hY : ∀ (s ℓ : ℂ), exp ℓ = s → ‖s‖ < ρ → Y s = F (N * ℓ) := by
    intro s ℓ hℓ hs
    have hs0 : s ≠ 0 := hℓ ▸ exp_ne_zero ℓ
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hℓ.trans (exp_log hs0).symm)
    have hmem : (N : ℂ) * log s ∈ Ω := w976304 _ (by rwa [exp_log hs0])
    have w455385 : (N : ℂ) * ℓ ∈ Ω := w976304 _ (by rwa [hℓ])
    rw [hk, show (N : ℂ) * (log s + k * (2 * π * I)) = N * log s + k * (N * (2 * π * I)) by
      ring] at w455385 ⊢
    exact (hper _ hmem k w455385).symm
  have w948063 : DifferentiableOn ℂ Y (ball 0 ρ \ {0}) := by
    rintro s ⟨hs, hs0⟩
    have w936455 : s ≠ 0 := hs0
    apply DifferentiableAt.differentiableWithinAt
    by_cases w295790 : s ∈ slitPlane
    · exact (w995398 _ (w976304 (log s) (by rwa [exp_log w936455, ← mem_ball_zero_iff]))).comp s
        ((differentiableAt_log w295790).const_mul _)
    · have hneg : -s ∈ slitPlane := by
        rw [mem_slitPlane_iff] at w295790 ⊢
        push Not at w295790
        left
        have w795422 : s.re ≠ 0 := fun h => w936455 (Complex.ext h w295790.2)
        simp only [neg_re]
        exact neg_pos.2 (lt_of_le_of_ne w295790.1 w795422)
      set ℓ : ℂ → ℂ := fun t => log (-t) + π * I with w832117
      have w155528 : ∀ t : ℂ, t ≠ 0 → exp (ℓ t) = t := by
        intro t ht
        simp [w832117, exp_add, exp_log (neg_ne_zero.2 ht), exp_pi_mul_I]
      have heq : (F ∘ fun t => (N : ℂ) * ℓ t) =ᶠ[𝓝 s] Y := by
        filter_upwards [isOpen_ball.mem_nhds hs, isOpen_compl_singleton.mem_nhds hs0]
          with t ht w846707
        exact (hY t (ℓ t) (w155528 t w846707) (mem_ball_zero_iff.1 ht)).symm
      have hd : DifferentiableAt ℂ (F ∘ fun t => (N : ℂ) * ℓ t) s := by
        refine (w995398 _ (w976304 (ℓ s) ?_)).comp s ?_
        · rw [w155528 s w936455]
          exact mem_ball_zero_iff.1 hs
        · exact (((differentiableAt_log hneg).comp s differentiableAt_id.neg).add_const _).const_mul _
      exact heq.differentiableAt_iff.1 hd
  set M : ℝ := 1 + ∑ _j : Fin d, (‖b 0‖ + 1) with w357003
  have w099323 : ∀ s ∈ ball (0 : ℂ) ρ \ {0}, ‖Y s‖ ≤ M := by
    rintro s ⟨hs, hs0⟩
    have w936455 : s ≠ 0 := hs0
    have hw := w976304 (log s) (by rwa [exp_log w936455, ← mem_ball_zero_iff])
    have w162088 := (hball _ (w728734 _ hw).1).2.1
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (w384922 (hF _ hw) i).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_le_pi_norm (c _) j).trans w162088.le
  set Y' := Function.update Y 0 (limUnder (𝓝[≠] (0 : ℂ)) Y) with w802602
  have w798551 : DifferentiableOn ℂ Y' (ball 0 ρ) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hρ) w948063
      ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact w099323 s hs⟩
  have w873498 : AnalyticAt ℂ Y' 0 := w798551.analyticAt (ball_mem_nhds 0 hρ)
  have w759487 : ∀ s ∈ ball (0 : ℂ) ρ, s ≠ 0 → b (s ^ N) = v (Y' s) := by
    intro s hs hs0
    have hw := w976304 (log s) (by rwa [exp_log hs0, ← mem_ball_zero_iff])
    have e1 : Y' s = Y s := Function.update_of_ne hs0 _ _
    have e2 : exp (N * log s) = s ^ N := by rw [exp_nat_mul, exp_log hs0]
    apply w951134
    rw [w447543, e1, w850221, ← e2]
    exact hF _ hw
  have w062429 : ContinuousAt (fun s : ℂ => b (s ^ N)) 0 := by
    exact hb.continuousAt.comp_of_eq (continuous_pow N).continuousAt (zero_pow hN.ne')
  have w066474 : ContinuousAt (fun s => v (Y' s)) 0 :=
    (w573381 (Y' 0) (mem_univ _)).continuousAt.comp w873498.continuousAt
  have h0 : b (0 ^ N) = v (Y' 0) := by
    have w597734 : (fun s : ℂ => b (s ^ N)) =ᶠ[𝓝[≠] 0] fun s => v (Y' s) := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
        with s hs hs0
      exact w759487 s hs hs0
    exact tendsto_nhds_unique ((w062429.tendsto.mono_left nhdsWithin_le_nhds).congr' w597734)
      (w066474.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨N, Y', hN, w873498, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with s hs
  by_cases hs0 : s = 0
  · subst hs0
    rw [h0, w447543]
  · rw [w759487 s hs hs0, w447543]

end w439130.w705092.w823593
