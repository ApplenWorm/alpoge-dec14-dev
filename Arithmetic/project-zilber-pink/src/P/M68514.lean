import P.M20876
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w581521.v783488
open w810138.w468798 w228282.w468798

private lemma w744486 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ))
    (w579066 : d → ℂ) (h0 : MvPolynomial.eval w579066 P.leadingCoeff ≠ 0) :
    ∃ R : ℝ, ∀ᶠ w in 𝓝 w579066, ∀ y : ℂ, w634623 P w y = 0 → ‖y‖ ≤ R := by
  set n := P.natDegree
  have hcont : ∀ i, Continuous fun w : d → ℂ => MvPolynomial.eval w (P.coeff i) :=
    fun i => MvPolynomial.continuous_eval _
  set M : ℝ := ∑ i ∈ Finset.range n, (‖MvPolynomial.eval w579066 (P.coeff i)‖ + 1)
  set δ : ℝ := ‖MvPolynomial.eval w579066 P.leadingCoeff‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.2 h0)
  refine ⟨max 1 (M / δ), ?_⟩
  have h1 : ∀ᶠ w in 𝓝 w579066, δ < ‖MvPolynomial.eval w (P.coeff n)‖ :=
    continuousAt_const.eventually_lt (hcont n).norm.continuousAt (half_lt_self (norm_pos_iff.2 h0))
  have h2 : ∀ᶠ w in 𝓝 w579066, ∀ i ∈ Finset.range n,
      ‖MvPolynomial.eval w (P.coeff i)‖ < ‖MvPolynomial.eval w579066 (P.coeff i)‖ + 1 :=
    (Filter.eventually_all_finset _).2 fun i _ =>
      (hcont i).norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [h1, h2] with w hw1 w503105 y hy
  by_contra hlt
  have hlt' : max 1 (M / δ) < ‖y‖ := lt_of_not_ge hlt
  have hy1 : 1 < ‖y‖ := (le_max_left _ _).trans_lt hlt'
  have w167360 : M / δ < ‖y‖ := (le_max_right _ _).trans_lt hlt'
  set c : ℕ → ℂ := fun i => MvPolynomial.eval w (P.coeff i)
  have hsum : ∑ i ∈ Finset.range n, c i * y ^ i + c n * y ^ n = 0 := by
    rw [← Finset.sum_range_succ]
    unfold w634623 at hy
    rw [Polynomial.eval_eq_sum_range' (n := n + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))] at hy
    simpa [c, Polynomial.coeff_map] using hy
  have htop : c n * y ^ n = -∑ i ∈ Finset.range n, c i * y ^ i := by linear_combination hsum
  have w800715 : ‖∑ i ∈ Finset.range n, c i * y ^ i‖ * ‖y‖ ≤ M * ‖y‖ ^ n := by
    calc ‖∑ i ∈ Finset.range n, c i * y ^ i‖ * ‖y‖
        ≤ (∑ i ∈ Finset.range n, ‖c i‖ * ‖y‖ ^ i) * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            (norm_sum_le_of_le _ fun i _ => by rw [norm_mul, norm_pow]) (norm_nonneg _)
      _ = ∑ i ∈ Finset.range n, ‖c i‖ * ‖y‖ ^ (i + 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range n, (‖MvPolynomial.eval w579066 (P.coeff i)‖ + 1) * ‖y‖ ^ n :=
          Finset.sum_le_sum fun i hi => mul_le_mul (w503105 i hi).le
            (pow_le_pow_right₀ hy1.le (Finset.mem_range.1 hi)) (by positivity) (by positivity)
      _ = M * ‖y‖ ^ n := by rw [Finset.sum_mul]
  have key : δ * ‖y‖ ^ (n + 1) ≤ M * ‖y‖ ^ n := by
    calc δ * ‖y‖ ^ (n + 1) ≤ ‖c n‖ * ‖y‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hw1.le (by positivity)
      _ = ‖c n * y ^ n‖ * ‖y‖ := by rw [norm_mul, norm_pow, pow_succ]; ring
      _ = ‖∑ i ∈ Finset.range n, c i * y ^ i‖ * ‖y‖ := by rw [htop, norm_neg]
      _ ≤ M * ‖y‖ ^ n := w800715
  have hpos : 0 < ‖y‖ ^ n := pow_pos (one_pos.trans hy1) n
  have hmul : δ * ‖y‖ * ‖y‖ ^ n ≤ M * ‖y‖ ^ n := by
    calc δ * ‖y‖ * ‖y‖ ^ n = δ * ‖y‖ ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ M * ‖y‖ ^ n := key
  have hle : δ * ‖y‖ ≤ M := le_of_mul_le_mul_right hmul hpos
  have : ‖y‖ ≤ M / δ := (le_div_iff₀ hδ).2 (by linarith)
  linarith

theorem w136779 : w350070 := by
  intro g m d e _ _ _ U Q w579066 hw0
  have hlc : ∀ j, MvPolynomial.eval w579066 (Q.P j).leadingCoeff ≠ 0 := by
    intro j hj
    obtain ⟨c, hc⟩ := Q.lc j
    exact hw0 (by rw [hc, map_mul, hj, zero_mul])
  choose R hR using fun j => w744486 (Q.P j) w579066 (hlc j)
  set B : ℝ := ∑ j, |R j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg (R j)
  have w544230 : ∀ j, R j ≤ B := fun j => (le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (R i)) (Finset.mem_univ j))
  obtain ⟨K', w155269, hK', w031074⟩ :=
    U.proper (closedBall (0 : m → ℂ) B) (isCompact_closedBall _ _)
  refine ⟨K' ×ˢ closedBall (0 : e → ℂ) B, hK'.prod (isCompact_closedBall _ _),
    fun q hq => w155269 hq.1, ?_⟩
  filter_upwards [Filter.eventually_all.2 hR] with w hw q hq
  obtain ⟨-, w480260, hroots⟩ := hq
  have w700477 : ∀ j, ‖Sum.elim (U.x q.1) q.2 j‖ ≤ B := fun j => (hw j _ (hroots j)).trans (w544230 j)
  obtain ⟨γ, hγ, w029894⟩ := w031074 q.1 w480260
    (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hB).2 fun i => w700477 (Sum.inl i)))
  exact ⟨γ, hγ, w029894,
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hB).2 fun k => w700477 (Sum.inr k))⟩

end w581521.v783488
