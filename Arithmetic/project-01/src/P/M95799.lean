import P.M45247
import P.M10022
set_option autoImplicit false
noncomputable section
namespace w810138.w250134.w172155
open MvPolynomial Complex Metric

theorem w775305 {N : ℕ} {ω : ℂ} (h : IsPrimitiveRoot ω N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ k : Fin N, (ω ^ a * (ω ^ b)⁻¹) ^ (k : ℕ) = if a = b then (N : ℂ) else 0 := by
  have w579066 : ω ^ b ≠ 0 := pow_ne_zero _ (h.ne_zero (by omega))
  split_ifs with e
  · rw [e, mul_inv_cancel₀ w579066]; simp
  · have n1 : ω ^ a * (ω ^ b)⁻¹ ≠ 1 := fun e' => e (h.pow_inj ha hb ((mul_inv_eq_one₀ w579066).1 e'))
    have := mul_geom_sum (ω ^ a * (ω ^ b)⁻¹) N
    rw [mul_pow, inv_pow, pow_right_comm ω a, pow_right_comm ω b, h.pow_eq_one, one_pow, one_pow, inv_one, one_mul,
      sub_self] at this
    rw [Fin.sum_univ_eq_sum_range fun k => (ω ^ a * (ω ^ b)⁻¹) ^ k]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 n1)

theorem w940624 {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : w418758 f D B) {μ : σ →₀ ℕ}
    (hμ : μ ∈ f.support) {ρ : ℝ} (hρ : 1 ≤ ρ) : |((f.coeff μ : ℤ) : ℝ)| * ρ ^ (∑ i, μ i) ≤ B * ρ ^ D := by
  classical
  obtain ⟨N, hN, w314287⟩ : ∃ N : ℕ, (∀ ν ∈ f.support, ∀ i, ν i < N) ∧ N ≠ 0 := ⟨f.totalDegree + 1, fun ν hν i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hν).trans (degreeOf_le_totalDegree f i)), by omega⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω N := ⟨_, isPrimitiveRoot_exp N w314287⟩
  have n1 : ‖ω‖ = 1 := hω.norm'_eq_one w314287
  have key : ∑ k : σ → Fin N, (∏ i, (ω ^ μ i)⁻¹ ^ (k i : ℕ)) * aeval (fun i => (ρ : ℂ) * ω ^ (k i : ℕ)) f =
      (f.coeff μ : ℤ) * (ρ : ℂ) ^ (∑ i, μ i) * N ^ Fintype.card σ := by
    have : ∀ ν : σ →₀ ℕ, ∑ k : σ → Fin N, (∏ i, (ω ^ μ i)⁻¹ ^ (k i : ℕ)) *
        (((f.coeff ν : ℤ) : ℂ) * ∏ i, ((ρ : ℂ) * ω ^ (k i : ℕ)) ^ ν i) =
        (f.coeff ν : ℤ) * (ρ : ℂ) ^ (∑ i, ν i) * ∏ i, ∑ k : Fin N, (ω ^ ν i * (ω ^ μ i)⁻¹) ^ (k : ℕ) := fun ν => by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum, mul_left_comm, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [mul_pow, mul_pow, pow_right_comm ω (k i : ℕ)]; ring
    simp only [aeval_def, eval₂_eq', Finset.mul_sum, eq_intCast]
    rw [Finset.sum_comm]
    simp only [this]
    rw [Finset.sum_eq_single_of_mem μ hμ fun ν hν ne => ?_]
    · rw [Finset.prod_congr rfl fun i _ => (w775305 hω (hN μ hμ i) (hN μ hμ i)).trans (if_pos rfl), Finset.prod_const,
        Finset.card_univ]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 ne
      rw [Finset.prod_eq_zero (Finset.mem_univ i) ((w775305 hω (hN ν hν i) (hN μ hμ i)).trans (if_neg hi)), mul_zero]
  have b := norm_sum_le_of_le Finset.univ (n := fun _ : σ → Fin N => B * ρ ^ D)
    (f := fun k => (∏ i, (ω ^ μ i)⁻¹ ^ (k i : ℕ)) * aeval (fun i => (ρ : ℂ) * ω ^ (k i : ℕ)) f) fun k _ => by
      rw [norm_mul, norm_prod]
      simp only [norm_pow, norm_inv, n1, one_pow, inv_one, Finset.prod_const_one, one_mul]
      exact h _ ρ hρ fun i => by
        rw [norm_mul, norm_pow, n1, one_pow, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [key, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, norm_mul, norm_mul,
    norm_pow, norm_pow, norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_natCast, Complex.norm_intCast,
    Nat.cast_pow, mul_comm] at b
  exact le_of_mul_le_mul_left b (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero w314287)) _)

theorem v527400 : w047994 := by
  intro σ _ f D B h
  have w858269 := h.v479103
  refine ⟨Finset.sup_le fun μ hμ => not_lt.1 fun l => ?_, fun μ => ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl] at l
    have a := w940624 h hμ (ρ := B + 1) (by linarith)
    have c : (1 : ℝ) ≤ |((f.coeff μ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (mem_support_iff.1 hμ)
    have d : (B + 1) ^ (D + 1) ≤ (B + 1) ^ ∑ i, μ i := pow_le_pow_right₀ (by linarith) l
    have e : 0 < (B + 1) ^ D := by positivity
    have g : 0 < (B + 1) ^ ∑ i, μ i := by positivity
    rw [pow_succ] at d
    nlinarith
  · by_cases hμ : μ ∈ f.support
    · simpa using w940624 h hμ le_rfl
    · rw [notMem_support_iff.1 hμ]; simpa using w858269

theorem v638756 : w260135 := by
  intro σ _ f D B hD hB t ρ hρ ht
  classical
  have w858269 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have c : f.support.card ≤ (D + 1) ^ Fintype.card σ := by
    have := Finset.card_le_card_of_injOn (s := f.support) (t := Fintype.piFinset fun _ : σ => Finset.range (D + 1))
      (fun ν => ⇑ν) (fun ν hν => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        (((monomial_le_degreeOf i hν).trans (degreeOf_le_totalDegree f i)).trans hD)))) DFunLike.coe_injective.injOn
    simpa using this
  rw [aeval_def, eval₂_eq']
  refine (norm_sum_le_of_le _ (n := fun _ => B * ρ ^ D) fun ν hν => ?_).trans ?_
  · rw [norm_mul, eq_intCast, Complex.norm_intCast, norm_prod]
    refine mul_le_mul (hB ν) ?_ (by positivity) w858269
    have l := (le_totalDegree hν).trans hD
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at l
    refine le_trans ?_ (pow_le_pow_right₀ hρ l)
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ht i) _
  · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)

theorem w107538 {σ : Type} [DecidableEq σ] (f : MvPolynomial σ ℤ) (t : σ → ℂ) (i : σ) (s : ℂ) :
    HasDerivAt (fun s => aeval (Function.update t i s) f) (aeval (Function.update t i s) (pderiv i f)) s := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, pderiv_C, map_zero]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add]
    refine hp.fun_mul ?_
    by_cases e : j = i
    · subst e
      simp only [Function.update_self, pderiv_X_self, map_one]
      exact hasDerivAt_id' s
    · simp only [Function.update_of_ne e, pderiv_X_of_ne e, map_zero]
      exact hasDerivAt_const _ _

theorem w042049 : w645496 := by
  intro σ f D B i
  classical
  have up : ∀ {t : σ → ℂ} {ρ : ℝ} {s : ℂ}, (∀ j, ‖t j‖ ≤ ρ) → ‖s‖ ≤ ρ → ∀ j, ‖Function.update t i s j‖ ≤ ρ :=
    fun h1 h2 j => by
      by_cases e : j = i
      · rw [e, Function.update_self]; exact h2
      · rw [Function.update_of_ne e]; exact h1 j
  have w309973 : ∀ t : σ → ℂ, Differentiable ℂ fun s => aeval (Function.update t i s) f := fun t s =>
    (w107538 f t i s).differentiableAt
  refine ⟨fun h t ρ hρ ht => ?_, fun m h t ρ hρ ht => ?_, fun h => ?_⟩
  · have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := t i) one_pos (w309973 t).diffContOnCl
      (C := B * (2 * ρ) ^ D) fun z hz => h _ _ (by linarith) (up (fun j => by linarith [ht j]) (by
        have := norm_le_norm_add_norm_sub' z (t i)
        rw [mem_sphere_iff_norm.1 hz] at this
        linarith [ht i]))
    rw [(w107538 f t i _).deriv, Function.update_eq_self, div_one, mul_pow] at this
    exact this.trans_eq (by ring)
  · have w575353 : ρ ≠ 0 := by linarith
    have := norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball (w309973 t).diffContOnCl
      (C := B * ρ ^ D) (z :=    t i) (fun z hz => by
        rw [frontier_ball _     w575353, mem_sphere_zero_iff_norm] at hz
        have := h _ ρ hρ (up    ht hz.le)
        rw [map_mul, map_pow,   aeval_X, Function.update_self, norm_mul, norm_pow, hz] at this
        exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hρ)).trans this)
      (by rw [closure_ball      _ w575353, mem_closedBall_zero_iff]; exact ht i)
    rwa [Function.update_eq_self] at this
  · obtain ⟨n, a, h1, h2⟩ := WfDvdMonoid.max_power_factor' h (x := X i) fun u => by
      simpa using u.map constantCoeff
    exact ⟨n, a, h2, h1⟩
end w810138.w250134.w172155
