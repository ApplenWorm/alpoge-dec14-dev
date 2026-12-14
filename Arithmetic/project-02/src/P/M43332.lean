import P.M86068

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

section Length
variable {ι : Type} [Fintype ι]

theorem w584610 (v : ι → ℂ) : 0 ≤ w142498 v := Finset.sum_nonneg fun _ _ => by positivity

theorem w140862 (v : ι → ℂ) : 1 ≤ 1 + w142498 v := le_add_of_nonneg_right (w584610 v)

theorem w754003 (v : ι → ℂ) : 0 < 1 + w142498 v := one_pos.trans_le (w140862 v)

theorem w086785 : Continuous (w142498 : (ι → ℂ) → ℝ) := by
  unfold w772194.w142498
  fun_prop

theorem w406581 (v : ι → ℂ) : w142498 v = 0 ↔ v = 0 := by
  unfold w772194.w142498
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  simp [funext_iff]

theorem w889701 (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ w142498 v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem w970712 (v : ι → ℂ) : ‖v‖ ^ 2 ≤ w142498 v := by
  rw [← Real.le_sqrt (norm_nonneg _) (w584610 v), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => (Real.le_sqrt (norm_nonneg _) (w584610 v)).2 (w889701 v i)

theorem w975710 (v : ι → ℂ) : w142498 v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
    gcongr
    exact norm_le_pi_norm v i
  simpa [w772194.w142498] using Finset.sum_le_card_nsmul _ _ _ h

theorem w124187 (c : ℂ) (v : ι → ℂ) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp [w772194.w142498, mul_pow, Finset.mul_sum]

theorem w785054 (v w : ι → ℂ) : w142498 (v + w) ≤ 2 * w142498 v + 2 * w142498 w := by
  simp only [w772194.w142498, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(v + w) i‖ ^ 2 ≤ (‖v i‖ + ‖w i‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

theorem w156146 {v w : ι → ℂ} (h : ‖w - v‖ ≤ 1) :
    1 + w142498 w ≤ (2 * Fintype.card ι + 2) * (1 + w142498 v) := by
  have h1 := w785054 v (w - v)
  have h2 := w975710 (w - v)
  have h3 : ‖w - v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have h4 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [add_sub_cancel] at h1
  nlinarith [w584610 v, mul_nonneg h4 (w584610 v), mul_le_mul_of_nonneg_left h3 h4]

end Length

variable {n : ℕ}

theorem w247572 (Q : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : v506607 n => MvPolynomial.eval ξ Q := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem w637747 (Q : MvPolynomial (Fin n) ℂ) : IsOpen {ξ : v506607 n | MvPolynomial.eval ξ Q ≠ 0} :=
  isOpen_ne_fun (w247572 Q).continuous continuous_const

theorem w060488 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) : ∃ ξ : v506607 n, MvPolynomial.eval ξ Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun ξ => by simpa using h ξ)

theorem w946840 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    Dense {ξ : v506607 n | MvPolynomial.eval ξ Q ≠ 0} := by
  obtain ⟨w545084, h₀⟩ := w060488 hQ
  have ha : AnalyticOnNhd ℂ (fun ξ : v506607 n => MvPolynomial.eval ξ Q) univ := AnalyticOnNhd.eval_mvPolynomial Q
  intro ξ
  rw [mem_closure_iff_frequently]
  intro h
  exact h₀ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ξ)
    (h.mono fun ζ hζ => by simpa using hζ) (mem_univ w545084))

private theorem w836153 (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : v506607 n, ‖MvPolynomial.eval ξ Q‖ ≤ C * √(1 + w142498 ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖ + 1, by positivity, fun ξ => ?_⟩
  have h1 : 1 ≤ √(1 + w142498 ξ) := Real.one_le_sqrt.2 (w140862 ξ)
  have h2 : ∀ i, ‖ξ i‖ ≤ √(1 + w142498 ξ) := fun i =>
    Real.le_sqrt_of_sq_le (by linarith [w889701 ξ i])
  calc ‖MvPolynomial.eval ξ Q‖ ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ * √(1 + w142498 ξ) ^ Q.totalDegree := by
        rw [MvPolynomial.eval_eq]
        refine norm_sum_le_of_le _ fun d hd => ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, √(1 + w142498 ξ) ^ d i := by
              simp only [norm_pow]
              gcongr with i
              exact h2 i
          _ ≤ _ := by
              rw [Finset.prod_pow_eq_pow_sum]
              exact pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        gcongr
        linarith

theorem w111741 (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : v506607 n, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + w142498 ξ) ^ Q.totalDegree := by
  obtain ⟨C, hC, h⟩ := w836153 Q
  refine ⟨C, hC, fun ξ => (h ξ).trans ?_⟩
  gcongr
  exact Real.sqrt_le_self_iff.2 (Or.inr (w140862 ξ))

theorem w513128 {O : Set (v506607 n)} (hO : IsOpen O) :
    ∃ (c : ℕ → v506607 n) (r : ℕ → ℝ), ⋃ k, ball (c k) (r k) = O := by
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z : v506607 n × ℝ // ball z.1 z.2 ⊆ O} => ball z.1.1 z.1.2) fun _ => isOpen_ball
  let z₀ : {z : v506607 n × ℝ // ball z.1 z.2 ⊆ O} := ⟨(0, 0), by simp⟩
  obtain ⟨e, he⟩ := (hT.insert z₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun k => (e k).1.1, fun k => (e k).1.2, subset_antisymm (iUnion_subset fun k => (e k).2) fun ξ hξ => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO ξ hξ
  have hm : ξ ∈ ⋃ z ∈ T, ball z.1.1 z.1.2 := hU ▸ mem_iUnion.2 ⟨⟨(ξ, r), hb⟩, mem_ball_self hr⟩
  obtain ⟨z, hz, w995904⟩ := mem_iUnion₂.1 hm
  obtain ⟨k, rfl⟩ : z ∈ range e := he ▸ mem_insert_of_mem _ hz
  exact mem_iUnion.2 ⟨k, w995904⟩

theorem w944152 {X : Type} (U : w166840 X n) (x : X) : 0 ≤ U.α x := Real.log_nonneg (w140862 _)

theorem w313124 {X : Type} (U : w166840 X n) (m : ℕ) (x : X) :
    Real.exp (m * U.α x) = (1 + w142498 (U.p x)) ^ m := by
  rw [Real.exp_nat_mul, w166840.α, Real.exp_log (w754003 _)]

end w439130.w705092.v776857
