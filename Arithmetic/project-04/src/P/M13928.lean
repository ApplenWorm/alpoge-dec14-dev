import P.M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.Core.w169365
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X]

private lemma w524542 {N : ℕ} (v : v506607 N) : w142498 v ≤ N * ‖v‖ ^ 2 := by
  unfold w142498
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

theorem w492222 (hS : w742713) {N : ℕ} {U : w166840 X N} (hU : U.w169128) {D : Set X}
    (hD : U.Ω ⊆ closure D) (w641463 : D ⊆ U.Ω) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) {g e : X → ℂ} (hg : U.w750543 g)
    (he : U.w750543 e) (he1 : e x₀ = 1) {Λ : X → ℝ} (hΛ : ContinuousOn Λ U.Ω) {C : ℝ} (μ : ℕ)
    (hb : ∀ w ∈ D, ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (w142498 (U.p w - U.p x₀) + ‖1 - e w‖ ^ 2) ^ μ) :
    U.w593040 g x₀ μ := by
  obtain ⟨hpc, -, -, w131380, w938110, hcont, -, -⟩ := hS N X U hU
  obtain ⟨O, σ, hσ, w538510, w507174, hdiff⟩ := (w938110 e).1 he x₀ hx₀
  set w545084 := U.p x₀
  have w143579 : DifferentiableAt ℂ (e ∘ σ) w545084 := hdiff.differentiableAt (hσ.1.mem_nhds w538510)
  obtain ⟨K, hK⟩ := w143579.hasFDerivAt.isBigO_sub.bound
  have htend : Tendsto U.p (𝓝[U.Ω] x₀) (𝓝 w545084) := hpc x₀ hx₀
  have h1 : ∀ᶠ w in 𝓝[U.Ω] x₀, ‖e (σ (U.p w)) - e (σ w545084)‖ ≤ K * ‖U.p w - w545084‖ := htend.eventually hK
  have h2 : ∀ᶠ w in 𝓝[U.Ω] x₀, σ (U.p w) = w := by
    have := w131380 O σ hσ w545084 w538510
    rwa [w507174] at this
  have h3 : ∀ᶠ w in 𝓝[U.Ω] x₀, Λ w < Λ x₀ + 1 :=
    (hΛ x₀ hx₀).eventually (gt_mem_nhds (lt_add_one (Λ x₀)))
  set A : ℝ := max C 0 * Real.exp (Λ x₀ + 1) * (N + K ^ 2) ^ μ with hA
  have w671926 : 0 ≤ A := by positivity
  have hloc : ∀ᶠ w in 𝓝[U.Ω] x₀, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - w545084‖ ^ μ := by
    filter_upwards [h1, h2, h3] with w hw1 w503105 w466624 w669210
    rw [w503105, w507174, he1] at hw1
    have w284176 : ‖1 - e w‖ ^ 2 ≤ K ^ 2 * ‖U.p w - w545084‖ ^ 2 := by
      rw [norm_sub_rev, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw1 2
    have hsum : w142498 (U.p w - w545084) + ‖1 - e w‖ ^ 2 ≤ (N + K ^ 2) * ‖U.p w - w545084‖ ^ 2 := by
      have := w524542 (U.p w - w545084)
      nlinarith
    have hnn : 0 ≤ w142498 (U.p w - w545084) + ‖1 - e w‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    have w462571 : (w142498 (U.p w - w545084) + ‖1 - e w‖ ^ 2) ^ μ ≤ (N + K ^ 2) ^ μ * (‖U.p w - w545084‖ ^ μ) ^ 2 := by
      calc _ ≤ ((N + K ^ 2) * ‖U.p w - w545084‖ ^ 2) ^ μ := pow_le_pow_left₀ hnn hsum μ
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 μ]
    have w354342 : Real.exp (Λ w) ≤ Real.exp (Λ x₀ + 1) := Real.exp_le_exp.2 w466624.le
    have hsq : ‖g w‖ ^ 2 ≤ A * (‖U.p w - w545084‖ ^ μ) ^ 2 := by
      calc ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (w142498 (U.p w - w545084) + ‖1 - e w‖ ^ 2) ^ μ := hb w w669210
        _ ≤ max C 0 * Real.exp (Λ w) * (w142498 (U.p w - w545084) + ‖1 - e w‖ ^ 2) ^ μ := by
          gcongr
          · exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (Λ x₀ + 1) * ((N + K ^ 2) ^ μ * (‖U.p w - w545084‖ ^ μ) ^ 2) := by
          gcongr
        _ = A * (‖U.p w - w545084‖ ^ μ) ^ 2 := by rw [hA]; ring
    calc ‖g w‖ = Real.sqrt (‖g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A * (‖U.p w - w545084‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * ‖U.p w - w545084‖ ^ μ := by
        rw [Real.sqrt_mul w671926, Real.sqrt_sq (by positivity)]
  obtain ⟨S, hS, w760918⟩ : ∃ S ∈ 𝓝[U.Ω] x₀, ∀ w ∈ S, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - w545084‖ ^ μ :=
    ⟨_, hloc, fun w hw => hw⟩
  obtain ⟨t, ht, hxt, htS⟩ := mem_nhdsWithin.1 hS
  refine ⟨Real.sqrt A, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)) self_mem_nhdsWithin] with z hz
  obtain ⟨hzt, w646642⟩ := hz
  have w553838 : z ∈ closure (t ∩ D) := ht.inter_closure ⟨hzt, hD w646642⟩
  have w673534 : t ∩ D ⊆ U.Ω := fun w hw => w641463 hw.2
  have w783857 : ContinuousWithinAt (fun w => ‖g w‖) (t ∩ D) z :=
    ((hcont g hg z w646642).norm).mono w673534
  have w194003 : ContinuousWithinAt (fun w => Real.sqrt A * ‖U.p w - w545084‖ ^ μ) (t ∩ D) z :=
    (((((hpc z w646642).sub continuousWithinAt_const).norm).pow μ).const_smul (Real.sqrt A)).mono w673534
  exact ContinuousWithinAt.closure_le w553838 w783857 w194003 fun w hw => w760918 w (htS ⟨hw.1, w673534 hw⟩) hw.2

end w439130.w705092.Core.w169365
