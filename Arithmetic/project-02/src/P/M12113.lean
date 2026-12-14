import P.M51216

noncomputable section

open Set Filter Topology Metric

namespace w439130.w705092.w057328
private lemma w631249 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (w713276 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) : ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      |Real.log (‖f s‖ ^ 2) - (analyticOrderNatAt f 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    obtain ⟨s, hs0, hs⟩ := ((analyticOrderAt_eq_top.1 h).filter_mono nhdsWithin_le_nhds |>.and w713276).exists
    exact hs hs0
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderNatAt_eq_iff htop).1 rfl
  have hcont : ContinuousAt (fun s => Real.log (‖g s‖ ^ 2)) 0 :=
    (hg.continuousAt.norm.pow 2).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))
  have h1 := Metric.tendsto_nhds.1 hcont.tendsto 1 one_pos
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  refine ⟨|Real.log (‖g 0‖ ^ 2)| + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and hfg)), self_mem_nhdsWithin] with s ⟨hs1, w344415, w874173⟩ hs0
  have w936455 : s ≠ 0 := hs0
  have hnorm : ‖f s‖ ^ 2 = (‖s‖ ^ 2) ^ analyticOrderNatAt f 0 * ‖g s‖ ^ 2 := by
    rw [w874173, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  rw [hnorm, Real.log_mul (pow_ne_zero _ (pow_ne_zero 2 (norm_ne_zero_iff.2 w936455)))
    (pow_ne_zero 2 (norm_ne_zero_iff.2 w344415)), Real.log_pow, add_sub_cancel_left]
  rw [Real.dist_eq] at hs1
  have := abs_sub_abs_le_abs_sub (Real.log (‖g s‖ ^ 2)) (Real.log (‖g 0‖ ^ 2))
  linarith

theorem w554680 : w844908 := by
  intro w727006 w586938 n X _ U T θ a ζ hU hT hθ hζ
  obtain ⟨w118699, -, w512758, w839050, w625085⟩ := hT
  obtain ⟨hVs, -, ⟨h, -, w976298, -⟩, w245098, -⟩ := w118699
  obtain ⟨w518035, -, w611045⟩ := hζ
  have w694545 : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _ |>.comp w518035
  have w745958 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s := w518035.eventually_analyticAt.mono fun s hs => hs.continuousAt
  have w040693 : T.V.w650034 (T.ι ∘ ζ) := by
    refine ⟨?_, fun i => ?_⟩
    · filter_upwards [w611045, nhdsWithin_le_nhds w745958] with s hs w890153
      exact ⟨(w839050.continuousAt (w512758.mem_nhds hs)).comp w890153, (w625085 _ hs).1⟩
    · refine (w694545 i).meromorphicAt.congr ?_
      filter_upwards [w611045] with s hs
      simp [(w625085 _ hs).2]
  have w691811 : T.V.Ω ⊆ U.Ω := fun x hx => by rw [w976298] at hx; exact hx.1
  have w852445 := (w586938 n X T.V hVs).1 _ w040693
  refine ⟨⟨w040693.1.mono fun s hs => ⟨hs.1, w691811 hs.2⟩, fun i => ?_⟩, ?_⟩
  · have w262958 : U.w418478 fun x => U.p x i := by
      simpa using (w727006.w998366 n X U hU.1).1 (MvPolynomial.X i)
    exact w852445.1 _ (w245098 _ w262958)
  · obtain ⟨C, hC⟩ := hθ
    have w728137 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ i, ζ s i ^ a i ≠ 0 :=
      w611045.mono fun s hs h0 => (hC _ hs).1 (by simp [h0])
    have hB : ∀ i, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (a i : ℝ) *
        |Real.log (‖ζ s i‖ ^ 2) - (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
      · exact ⟨0, Eventually.of_forall fun s => by simp [h0]⟩
      · obtain ⟨B, hB⟩ := w631249 (w694545 i)
          (w728137.mono fun s hs h0 => hs (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0, hpos.ne'])))
        exact ⟨a i * B, hB.mono fun s hs => mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)⟩
    choose B hB using hB
    refine ⟨C + ∑ i, B i, ?_⟩
    filter_upwards [w611045, w728137, eventually_all.2 hB] with s hs hp hb
    have hθs := (hC _ hs).2
    have w463900 : Real.log (‖(∏ i, ζ s i ^ a i)⁻¹‖ ^ 2) = -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2) := by
      rw [norm_inv, inv_pow, Real.log_inv, norm_prod, ← Finset.prod_pow, Real.log_prod]
      · exact congrArg _ (Finset.sum_congr rfl fun i _ => by
          rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.log_pow])
      · exact fun i _ => pow_ne_zero 2 (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 hp i (Finset.mem_univ i)))
    simp only [w463900] at hθs
    have key : θ ((T.ι ∘ ζ) s) - (-∑ i, (a i : ℝ) * (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ)) *
        Real.log (‖s‖ ^ 2) = (θ (T.ι (ζ s)) - -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2)) -
          ∑ i, (a i : ℝ) * (Real.log (‖ζ s i‖ ^ 2) -
            (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)) := by
      simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, mul_assoc]
      ring
    push_cast
    rw [key]
    refine (abs_sub _ _).trans (add_le_add hθs ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [abs_mul, Nat.abs_cast]
    exact hb i

end w439130.w705092.w057328
