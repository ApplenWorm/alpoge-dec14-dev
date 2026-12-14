module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w056416

private theorem w685516 {E : ℂ → ℂ} (hE : Differentiable ℂ E) {C : ℝ}
    {K : ℕ} (hb : ∀ s, ‖E s‖ ≤ C * (1 + ‖s‖) ^ K) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ K ∧ ∀ s, E s = q.eval s := by
  have hC : 0 ≤ C := by
    have h1 : 0 < (1 + ‖(0 : ℂ)‖) ^ K := by positivity
    exact (mul_nonneg_iff_of_pos_right h1).1 ((norm_nonneg _).trans (hb 0))
  have w307406 : ∀ n, K < n → iteratedDeriv n E 0 = 0 := by
    intro n hn
    apply norm_le_zero_iff.1
    have hM : ∀ R : ℝ, 1 ≤ R → ‖iteratedDeriv n E 0‖ ≤ (n.factorial * C * 2 ^ K) / R := by
      intro R hR
      have w221876 : 0 < R := by linarith
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := C * (1 + R) ^ K)
        n w221876 hE.diffContOnCl (fun z hz => by
          have hz' : ‖z‖ = R := by simpa using hz
          rw [← hz']
          exact hb z)
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) w221876]
      have h2 : (1 + R) ^ K ≤ 2 ^ K * R ^ K := by
        rw [← mul_pow]
        gcongr
        linarith
      have h3 : R ^ K * R ≤ R ^ n := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hR (by omega)
      calc (n.factorial : ℝ) * (C * (1 + R) ^ K) * R
          ≤ n.factorial * (C * (2 ^ K * R ^ K)) * R := by gcongr
        _ = n.factorial * C * 2 ^ K * (R ^ K * R) := by ring
        _ ≤ n.factorial * C * 2 ^ K * R ^ n := by gcongr
    have ht : Filter.Tendsto (fun R : ℝ => (n.factorial * C * 2 ^ K) / R) Filter.atTop
        (nhds 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
    exact ge_of_tendsto ht ((Filter.eventually_ge_atTop 1).mono hM)
  refine ⟨∑ i ∈ Finset.range (K + 1),
    Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i E 0) * Polynomial.X ^ i, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  · intro s
    rw [← Complex.taylorSeries_eq_of_entire' 0 s hE, tsum_eq_sum (s := Finset.range (K + 1))]
    · rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    · intro b hb'
      rw [w307406 b (by simpa using hb')]
      simp

private theorem w324655 {Z : Finset ℂ} {e : ℂ → ℂ}
    (he : DifferentiableOn ℂ e (↑Z)ᶜ) {C : ℝ} {K : ℕ}
    (hb : ∀ s ∉ Z, ‖e s‖ ≤ C * (1 + ‖s‖) ^ K) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s ∉ Z, E s = e s) ∧
      ∀ s, ‖E s‖ ≤ C * (1 + ‖s‖) ^ K := by
  have hopen : IsOpen ((↑Z : Set ℂ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
  set E : ℂ → ℂ := fun s => (nhdsWithin s {s}ᶜ).limUnder e with w730890
  have w748464 : ∀ s ∉ Z, E s = e s := by
    intro s hs
    have hc : ContinuousAt e s :=
      (he.differentiableAt (hopen.mem_nhds (by simpa using hs))).continuousAt
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hdiff : Differentiable ℂ E := by
    intro c
    set U : Set ℂ := (↑(Z.erase c) : Set ℂ)ᶜ
    have hU : IsOpen U := (Z.erase c).finite_toSet.isClosed.isOpen_compl
    have hcU : c ∈ U := by simp [U]
    set S : Set ℂ := U ∩ Metric.ball c 1
    have hSo : IsOpen S := hU.inter Metric.isOpen_ball
    have w234599 : c ∈ S := ⟨hcU, Metric.mem_ball_self one_pos⟩
    have w249481 : ∀ z ∈ S \ {c}, z ∉ Z := by
      rintro z ⟨⟨w453528, -⟩, w100591⟩ w023101
      exact w453528 (by simpa [Finset.mem_erase] using And.intro w023101 w100591)
    have hd : DifferentiableOn ℂ e (S \ {c}) := he.mono fun z hz => by simpa using w249481 z hz
    have hbdd : BddAbove (norm ∘ e '' (S \ {c})) := by
      refine ⟨C * (2 + ‖c‖) ^ K, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have w922698 : ‖z‖ ≤ ‖c‖ + 1 := by
        have := hz.1.2
        rw [Metric.mem_ball, dist_eq_norm] at this
        have := norm_le_norm_add_norm_sub' z c
        linarith [norm_sub_rev z c]
      have hC : 0 ≤ C := by
        have h1 : 0 < (1 + ‖z‖) ^ K := by positivity
        exact (mul_nonneg_iff_of_pos_right h1).1 ((norm_nonneg _).trans (hb z (w249481 z hz)))
      calc ‖e z‖ ≤ C * (1 + ‖z‖) ^ K := hb z (w249481 z hz)
        _ ≤ C * (2 + ‖c‖) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) K) hC
    have hF := Complex.differentiableOn_update_limUnder_of_bddAbove (hSo.mem_nhds w234599) hd hbdd
    refine (hF.differentiableAt (hSo.mem_nhds w234599)).congr_of_eventuallyEq ?_
    filter_upwards [hSo.mem_nhds w234599] with z hz
    by_cases w100591 : z = c
    · subst w100591
      rw [Function.update_self]
    · rw [Function.update_of_ne w100591]
      exact w748464 z (w249481 z ⟨hz, w100591⟩)
  refine ⟨E, hdiff, w748464, ?_⟩
  have hclosed : IsClosed {t : ℂ | ‖E t‖ ≤ C * (1 + ‖t‖) ^ K} :=
    isClosed_le hdiff.continuous.norm (by fun_prop)
  have hsub : (↑Z : Set ℂ)ᶜ ⊆ {t : ℂ | ‖E t‖ ≤ C * (1 + ‖t‖) ^ K} := by
    intro t ht
    have ht' : t ∉ Z := by simpa using ht
    simp only [Set.mem_ofPred_eq]
    rw [w748464 t ht']
    exact hb t ht'
  have w692779 : Dense ((↑Z : Set ℂ)ᶜ) := Z.countable_toSet.dense_compl ℂ
  intro s
  have := closure_minimal hsub hclosed
  rw [w692779.closure_eq] at this
  exact this (Set.mem_univ s)

theorem w731859 {Z : Finset ℂ} {e : ℂ → ℂ} (he : DifferentiableOn ℂ e (↑Z)ᶜ) {C : ℝ} {K : ℕ}
    (hb : ∀ s ∉ Z, ‖e s‖ ≤ C * (1 + ‖s‖) ^ K) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ K ∧ ∀ s ∉ Z, e s = q.eval s := by
  obtain ⟨E, hE, w748464, w148147⟩ := w324655 he hb
  obtain ⟨q, hq, w880555⟩ := w685516 hE w148147
  exact ⟨q, hq, fun s hs => by rw [← w748464 s hs, w880555 s]⟩

end w439130.w056416
