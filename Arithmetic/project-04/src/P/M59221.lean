import P.M49901

open MvPolynomial

namespace w439130.w772194.w084838

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w245975 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (hk : ∀ a : k, v (algebraMap k K a) ≤ 1) (ξ : σ → K) {μ : Γ} (hμ : 1 ≤ μ)
    (hξ : ∀ i, v (ξ i) ≤ μ)
    (c : MvPolynomial σ k) : v (aeval ξ c) ≤ μ ^ c.totalDegree := by
  conv_lhs => rw [c.as_sum, map_sum]
  refine v.map_sum_le fun s hs => ?_
  rw [aeval_monomial, map_mul]
  have w728137 : v (s.prod fun i e => ξ i ^ e) ≤ μ ^ (s.sum fun _ e => e) := by
    rw [Finsupp.prod, map_prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hξ i) _
  calc v (algebraMap k K (c.coeff s)) * v (s.prod fun i e => ξ i ^ e)
        ≤ 1 * μ ^ (s.sum fun _ e => e) :=
        mul_le_mul' (hk _) w728137
    _ ≤ μ ^ c.totalDegree := by rw [one_mul]; exact pow_le_pow_right₀ hμ (le_totalDegree hs)

theorem w483232 {n j : ℕ} (ξ : Fin n → K) (w : K)
    (Q : Polynomial (MvPolynomial (Fin n) k))
    (hQ : Q.Monic) (hw : w492717 ξ w Q = 0) (hb : v992012 j Q) :
    w685947 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w := by
  intro O hO
  set v := O.valuation
  set y : Fin (n + 1) → K := Fin.cons 1 ξ
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => v (y i)) Finset.univ_nonempty
  refine ⟨i₀, ?_⟩
  set μ := v (y i₀)
  have hμ : 1 ≤ μ := by simpa [y] using hi₀ 0 (Finset.mem_univ _)
  have hξ : ∀ i, v (ξ i) ≤ μ := fun i => by simpa [y] using hi₀ i.succ (Finset.mem_univ _)
  have hk : ∀ a : k, v (algebraMap k K a) ≤ 1 := fun a => (O.valuation_le_one_iff _).2 (hO a)
  rw [map_pow]
  by_contra hlt
  rw [not_le] at hlt
  have hc : ∀ r, v (aeval ξ (Q.coeff r)) ≤ (μ ^ j) ^ (Q.natDegree - r) := fun r =>
    (w245975 v hk ξ hμ hξ _).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hμ (hb r))
  have hw0 : v w ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  unfold w492717 at hw
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hQ.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at hw
  apply_fun v at hw
  rw [Valuation.map_neg, map_pow] at hw
  refine (ne_of_lt ?_) hw
  refine v.map_sum_lt (pow_ne_zero _ hw0) fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [map_mul, map_pow]
  calc v ((aeval ξ).toRingHom (Q.coeff r)) * v w ^ r ≤ (μ ^ j) ^ (Q.natDegree - r) * v w ^ r :=
        mul_le_mul_left (hc r) _
    _ < v w ^ (Q.natDegree - r) * v w ^ r :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by omega))
          (pow_pos (zero_lt_iff.2 hw0) _)
    _ = v w ^ Q.natDegree := by rw [← pow_add]; congr 1; omega

end w439130.w772194.w084838
