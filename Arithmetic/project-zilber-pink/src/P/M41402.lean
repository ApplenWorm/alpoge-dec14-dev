import Mathlib

namespace v648205.w838313.v821188

open Complex MeasureTheory

private lemma w466994 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ι → ℝ, ‖t‖ ≤ K * ‖φ t‖ := by
  let e := (LinearEquiv.ofInjective φ hφ).toContinuousLinearEquiv
  refine ⟨‖(e.symm : LinearMap.range φ →L[ℝ] (ι → ℝ))‖, norm_nonneg _, fun t ↦ ?_⟩
  have h1 : e.symm (e t) = t := e.symm_apply_apply t
  have h2 : ‖(e t : E)‖ = ‖φ t‖ := by
    simp [e, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofInjective_apply]
  calc ‖t‖ = ‖e.symm (e t)‖ := by rw [h1]
    _ ≤ ‖(e.symm : LinearMap.range φ →L[ℝ] (ι → ℝ))‖ * ‖e t‖ :=
        (e.symm : LinearMap.range φ →L[ℝ] (ι → ℝ)).le_opNorm (e t)
    _ = ‖(e.symm : LinearMap.range φ →L[ℝ] (ι → ℝ))‖ * ‖φ t‖ := by
        rw [← h2]; rfl

private lemma w088779 (a b c : ℝ) (hc : 0 < c) : 2 * a * b - c * b ^ 2 ≤ a ^ 2 / c := by
  rw [le_div_iff₀ hc]
  nlinarith [sq_nonneg (a - c * b)]

private lemma w685651 {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    ∏ i, (1 + |t i|) ^ 2 ≤ Real.exp (2 * (Fintype.card ι : ℝ) * ‖t‖) := by
  calc ∏ i, (1 + |t i|) ^ 2 ≤ ∏ _i : ι, Real.exp (2 * ‖t‖) := by
        apply Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
        intro i _
        have hi : |t i| ≤ ‖t‖ := by
          have := norm_le_pi_norm t i
          rwa [Real.norm_eq_abs] at this
        calc (1 + |t i|) ^ 2 ≤ Real.exp (|t i|) ^ 2 := by
              gcongr
              linarith [Real.add_one_le_exp (|t i|)]
          _ = Real.exp (2 * |t i|) := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (2 * ‖t‖) := by gcongr
    _ = Real.exp (2 * (Fintype.card ι : ℝ) * ‖t‖) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ]; ring_nf

theorem w982998 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) (x₀ : E) (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∃ C' : ℝ, ∀ t : ι → ℝ, ‖g (x₀ + φ t)‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
  obtain ⟨K, hK, w216465⟩ := w466994 φ hφ
  set n : ℝ := (Fintype.card ι : ℝ)
  set B : ℝ := (n * K) ^ 2 / c + 2 * n * K * ‖x₀‖
  refine ⟨max C 0 * Real.exp B, fun t ↦ ?_⟩
  set y := x₀ + φ t
  have hP : 0 < ∏ i, (1 + |t i|) ^ 2 := Finset.prod_pos (fun i _ ↦ by positivity)
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hP]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hφt : ‖φ t‖ ≤ ‖y‖ + ‖x₀‖ := by
    have : φ t = y - x₀ := by simp [y]
    rw [this]; exact norm_sub_le _ _
  have w354342 : Real.exp (-c * ‖y‖ ^ 2) * ∏ i, (1 + |t i|) ^ 2 ≤ Real.exp B := by
    calc Real.exp (-c * ‖y‖ ^ 2) * ∏ i, (1 + |t i|) ^ 2
        ≤ Real.exp (-c * ‖y‖ ^ 2) * Real.exp (2 * n * ‖t‖) := by
          gcongr; exact w685651 t
      _ = Real.exp (2 * n * ‖t‖ - c * ‖y‖ ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B := by
          apply Real.exp_le_exp.mpr
          have h1 : 2 * n * ‖t‖ ≤ 2 * (n * K) * ‖y‖ + 2 * n * K * ‖x₀‖ := by
            have := w216465 t
            have h2 : 2 * n * ‖t‖ ≤ 2 * n * (K * ‖φ t‖) := by gcongr
            have h3 : 2 * n * (K * ‖φ t‖) ≤ 2 * n * (K * (‖y‖ + ‖x₀‖)) := by gcongr
            nlinarith
          have h4 := w088779 (n * K) ‖y‖ c hc
          simp only [B]; linarith
  calc ‖g y‖ * ∏ i, (1 + |t i|) ^ 2 ≤ (max C 0 * Real.exp (-c * ‖y‖ ^ 2)) * ∏ i, (1 + |t i|) ^ 2 := by
        gcongr
        exact (hg y).trans (by gcongr; exact le_max_left _ _)
    _ = max C 0 * (Real.exp (-c * ‖y‖ ^ 2) * ∏ i, (1 + |t i|) ^ 2) := by ring
    _ ≤ max C 0 * Real.exp B := by gcongr

private lemma w407831 :
    Summable fun k : ℤ ↦ ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  have hN : Summable fun n : ℕ ↦ ((1 + |((n : ℤ) : ℝ)|) ^ 2)⁻¹ := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h.congr fun n ↦ ?_
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    field_simp
    ring
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hN, hN.congr fun n ↦ ?_⟩
  push_cast
  rw [abs_neg]

private lemma w753738 {ι : Type*} [Fintype ι] (f : ℤ → ℝ) (w029106 : 0 ≤ f)
    (hf : Summable f) : Summable fun k : ι → ℤ ↦ ∏ i, f (k i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' m, f m) (fun k ↦ Finset.prod_nonneg
    (fun i _ ↦ w029106 _)) fun s ↦ ?_
  let T : ι → Finset ℤ := fun i ↦ s.image (fun k ↦ k i)
  have hsub : s ⊆ Fintype.piFinset T := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ hk
  calc ∑ k ∈ s, ∏ i, f (k i) ≤ ∑ k ∈ Fintype.piFinset T, ∏ i, f (k i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ ↦ Finset.prod_nonneg (fun i _ ↦ w029106 _))
    _ = ∏ i, ∑ m ∈ T i, f m := (Finset.prod_univ_sum T (fun _ m ↦ f m)).symm
    _ ≤ ∏ _i : ι, ∑' m, f m := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Finset.sum_nonneg (fun m _ ↦ w029106 m)
        · intro i _; exact hf.sum_le_tsum _ (fun m _ ↦ w029106 m)

theorem w577713 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) (x₀ : E) (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    Summable fun k : ι → ℤ ↦ ‖g (x₀ + φ (fun i ↦ (k i : ℝ)))‖ := by
  classical
  obtain ⟨C', hC'⟩ := w982998 φ hφ C c hc x₀ g hg
  have hs := (w753738 (ι := ι) (fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹)
    (fun m ↦ by positivity) w407831).mul_left C'
  exact Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ hC' _) hs

end v648205.w838313.v821188
