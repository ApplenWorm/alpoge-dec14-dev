import P.M40020

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607 w142498)

section Local
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private def w038284 (C : w166840 X 1) (π : Z → X) (s : Z → ℂ) (t : ℂ) : ℝ :=
  ∏ᶠ x ∈ C.v288850 (v749107 t), √(v333875 π s x)

private lemma w849928 (w350877 : w624356) (w641307 : w488330) {C : w166840 X 1} {π : Z → X} {s : Z → ℂ}
    {L : X → ℝ} (hC : C.w169128) (hP : v431334 G π C.Ω) (hS : w934487 C π s L) (hLc : ContinuousOn L C.Ω)
    {t : ℂ} (ht : t ∉ v852754 C) :
    ∃ O : Set ℂ, IsOpen O ∧ t ∈ O ∧ ∃ (y : Fin C.v957260 → ℂ → X) (Φ : Fin C.v957260 → ℂ → lp (fun _ : G => ℂ) 2),
      (∀ i, DifferentiableOn ℂ (Φ i) O) ∧ ∀ w ∈ O, BijOn (fun i => y i w) univ (C.v288850 (v749107 w)) ∧
        (∀ i, ‖Φ i w‖ ^ 2 = v333875 π s (y i w)) ∧ w038284 C π s w = ∏ i, ‖Φ i w‖ := by
  obtain ⟨-, hfin, hsplit, -, w681908⟩ := w350877 X Z G C π hC hP
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := hsplit _ Metric.isOpen_ball (convex_ball t ε) hball
  have w887369 := fun i => (w681908 _ (τ i) (hτ i)).2.2.2 s L hS hLc
  choose Φ hΦ w076390 using fun i => w641307 G _ _ (w887369 i).1
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hε, fun i w => π (τ i w), Φ, hΦ, fun w hw => ?_⟩
  have hnorm : ∀ i, ‖Φ i w‖ ^ 2 = v333875 π s (π (τ i w)) := fun i => by
    rw [((w076390 i) w hw).2, ((w887369 i).2 w hw)]
  refine ⟨hbij w hw, hnorm, ?_⟩
  rw [w038284, ← finprod_mem_eq_of_bijOn (f := fun i => √(v333875 π s (π (τ i w)))) _ (hbij w hw)
    (fun i _ => rfl), finprod_mem_univ, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hnorm i, Real.sqrt_sq (norm_nonneg _)]

end Local

private lemma w605876 {q u l K : ℝ} {a D : ℕ} (hq : 0 < q) (hu : 0 < u)
    (h : l ≤ a * ((D + 1) * Real.log u - Real.log q) + K) :
    q ^ a * Real.exp l ≤ Real.exp K * u ^ (a * (D + 1)) := by
  rw [← Real.exp_log (pow_pos hq a), ← Real.exp_log (pow_pos hu (a * (D + 1))), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow, Real.log_pow]
  push_cast
  nlinarith [h]

theorem w716943 : w672965 := by
  intro w080602 w350877 w641307 w614938 X Z G _ _ _ _ C π s L hC hP hL hS w230075
  obtain ⟨⟨Q, w307765, hQ⟩, -⟩ := w350877 X Z G C π hC hP
  obtain ⟨-, -, -, -, -, -, -, -, w577631⟩ := w080602.w998366 1 X C hC
  obtain ⟨hLc, a, K, hK⟩ := w577631 L hL
  obtain ⟨C₀, hC₀⟩ := hS.2
  have hroots : ∀ t, t ∉ v852754 C ↔ Q.eval t ≠ 0 := fun t => by simp only [v852754, Set.mem_ofPred_eq, hQ]
  have w998640 : ∀ x ∈ C.Ω, ∀ A : Finset (π ⁻¹' {x}), ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro x hx A
    have h := hC₀ x hx (A.map (Function.Embedding.subtype _)) (by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
      exact w.2)
    simpa [Finset.sum_map] using h
  have hsum : ∀ x ∈ C.Ω, Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 :=
    fun x hx => summable_of_sum_le (fun _ => sq_nonneg _) (w998640 x hx)
  have w989159 : ∀ x ∈ C.Ω, v333875 π s x ≤ C₀ * Real.exp (L x) :=
    fun x hx => Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (w998640 x hx)
  have w781138 : ∀ x ∈ C.Ω, ∀ z, π z = x → s z ≠ 0 → 0 < v333875 π s x := fun x hx z hz hs =>
    (hsum x hx).tsum_pos (fun _ => sq_nonneg _) ⟨z, hz⟩ (by positivity)
  have w580005 : ∀ x, (∀ z, π z = x → s z = 0) → v333875 π s x = 0 := by
    intro x h
    have h0 : (fun z : π ⁻¹' {x} => ‖s z‖ ^ 2) = 0 := funext fun z => by simp [h z z.2]
    simp only [v333875, h0]
    exact tsum_zero
  have hn : ∀ t : ℂ, w142498 (v749107 t) = ‖t‖ ^ 2 := fun t => by simp [w142498, v749107]
  have key := fun t (ht : Q.eval t ≠ 0) => w849928 w350877 w641307 hC hP hS hLc ((hroots t).2 ht)
  refine (w614938 Q (w038284 C π s) (a * C.v957260) (a * (C.Δ.totalDegree + 1) * C.v957260)
    ((|C₀| * Real.exp K) ^ C.v957260) w307765 ?_ ?_ ?_).subset ?_
  · intro t ht
    obtain ⟨O, hO, w686547, y, Φ, hΦ, hw⟩ := key t ht
    have w041700 : O ∈ 𝓝 t := hO.mem_nhds w686547
    have hcont : ContinuousAt (fun w => ∏ i, ‖Φ i w‖) t :=
      (continuousOn_finsetProd _ fun i _ => (hΦ i).continuousOn.norm).continuousAt w041700
    exact (hcont.congr (eventually_of_mem w041700 fun w hw' => ((hw w hw').2.2).symm)).continuousWithinAt
  · intro t ht
    obtain ⟨O, hO, w686547, y, Φ, hΦ, hw⟩ := key t ht
    obtain ⟨hbij, hnorm, hN⟩ := hw t w686547
    have w041700 : O ∈ 𝓝 t := hO.mem_nhds w686547
    refine ⟨?_, ?_, ?_⟩
    · have w717004 : 0 < ‖Q.eval t‖ := norm_pos_iff.2 ht
      have hu : 0 < 1 + ‖t‖ ^ 2 := by positivity
      have w313712 : ∀ i, ‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2 ≤
          |C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1)) := by
        intro i
        obtain ⟨hx, hpx⟩ := hbij.mapsTo (mem_univ i)
        have w031730 : C.p (y i t) = v749107 t := hpx
        have hKx : L (y i t) ≤ a * ((C.Δ.totalDegree + 1) * Real.log (1 + ‖t‖ ^ 2) - Real.log ‖Q.eval t‖) + K := by
          have := hK (y i t) hx
          simpa only [w166840.α, w031730, hn, ← hQ] using this
        have h2 := w605876 w717004 hu hKx
        rw [hnorm i]
        calc ‖Q.eval t‖ ^ a * v333875 π s (y i t) ≤ ‖Q.eval t‖ ^ a * (|C₀| * Real.exp (L (y i t))) := by
              gcongr
              exact (w989159 _ hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
          _ = |C₀| * (‖Q.eval t‖ ^ a * Real.exp (L (y i t))) := by ring
          _ ≤ |C₀| * (Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by gcongr
          _ = _ := by ring
      calc ‖Q.eval t‖ ^ (a * C.v957260) * w038284 C π s t ^ 2 = ∏ i, (‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2) := by
            rw [hN, Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul, Finset.prod_pow]
        _ ≤ ∏ _i : Fin C.v957260, (|C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => w313712 i
        _ = _ := by rw [Fin.prod_const, mul_pow, ← pow_mul]
    · choose ℓ hℓ w890528 using fun i => exists_dual_vector'' ℂ (Φ i t)
      refine ⟨fun w => ∏ i, ℓ i (Φ i w), ?_, ?_, ?_⟩
      · have hd : DifferentiableOn ℂ (∏ i, fun w => ℓ i (Φ i w)) O :=
          DifferentiableOn.finsetProd fun i _ => (ℓ i).differentiable.comp_differentiableOn (hΦ i)
        have he : (∏ i, fun w => ℓ i (Φ i w)) = fun w => ∏ i, ℓ i (Φ i w) := by
          ext w
          simp [Finset.prod_apply]
        exact (he ▸ hd).analyticAt w041700
      · simp only [norm_prod, w890528, hN]
        exact Finset.prod_congr rfl fun i _ => by simp
      · filter_upwards [w041700] with w hw'
        rw [(hw w hw').2.2, norm_prod]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
          ((ℓ i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hℓ i))
    · intro h0
      rw [hN] at h0
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
      have w802658 : Φ i t = 0 := norm_eq_zero.1 hi
      obtain ⟨c, hc⟩ := ((hΦ i).differentiableAt w041700).hasFDerivAt.isBigO_sub.bound
      have w752278 : ∀ᶠ w in 𝓝 t, ∀ j, ‖Φ j w‖ < ‖Φ j t‖ + 1 := eventually_all.2 fun j =>
        ((hΦ j).differentiableAt w041700).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
      refine ⟨c * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1), ?_⟩
      filter_upwards [w041700, hc, w752278] with w hw' w351557 w653346
      rw [w802658, sub_zero] at w351557
      rw [(hw w hw').2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc ‖Φ i w‖ * ∏ j ∈ Finset.univ.erase i, ‖Φ j w‖
          ≤ (c * ‖w - t‖) * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1) :=
            mul_le_mul w351557 (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => (w653346 j).le)
              (Finset.prod_nonneg fun j _ => norm_nonneg _) ((norm_nonneg _).trans w351557)
        _ = _ := by ring
  · obtain ⟨t, ht, w335641⟩ := w230075
    have w717004 := (hroots t).1 ht
    obtain ⟨O, hO, w686547, y, Φ, hΦ, hw⟩ := key t w717004
    obtain ⟨hbij, hnorm, hN⟩ := hw t w686547
    refine ⟨t, w717004, ?_⟩
    rw [hN, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨z, hz, w240261⟩ := w335641 _ (hbij.mapsTo (mem_univ i))
    have hpos := w781138 _ (hbij.mapsTo (mem_univ i)).1 z hz w240261
    rw [← hnorm i] at hpos
    intro h
    rw [h] at hpos
    simp at hpos
  · intro t ht
    simp only [Set.mem_ofPred_eq, w233207] at ht
    push Not at ht
    obtain ⟨x, hx, w579418⟩ := ht
    have hpx : C.p x = v749107 t := hx.2
    have w717004 : Q.eval t ≠ 0 := by rw [hQ, ← hpx]; exact hC.2.1 x hx.1
    obtain ⟨O, hO, w686547, y, Φ, hΦ, hw⟩ := key t w717004
    obtain ⟨hbij, hnorm, hN⟩ := hw t w686547
    obtain ⟨i, -, hi⟩ := hbij.surjOn hx
    have hi' : y i t = x := hi
    refine ⟨w717004, ?_⟩
    rw [hN]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h0 : v333875 π s x = 0 := w580005 x w579418
    rw [← hi', ← hnorm i] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 h0

end w439130.w705092.Order
