module
public import P.M61491

public section

namespace w387988.w623502

open Height AdmissibleAbsValues MvPolynomial Module Real Finset w351061

variable {K : Type*} [Field K]

private lemma w797177 {P : MvPolynomial (Fin 2) ℤ} {a : ℕ} (hP : ∀ i, P.degreeOf i ≤ a) :
    #P.support ≤ (a + 1) ^ 2 := by
  calc #P.support ≤ #(range (a + 1) ×ˢ range (a + 1)) := by
        refine card_le_card_of_injOn (fun μ ↦ (μ 0, μ 1)) (fun μ hμ ↦ ?_) fun μ _ ν _ h ↦ ?_
        · simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, Nat.lt_succ_iff]
          exact ⟨(monomial_le_degreeOf 0 hμ).trans (hP 0),
            (monomial_le_degreeOf 1 hμ).trans (hP 1)⟩
        · simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i <;> simp [h.1, h.2]
    _ = (a + 1) ^ 2 := by simp [sq]

private lemma w877722 (P : MvPolynomial (Fin 2) ℤ) (z w : K) :
    aeval ![z, w] P = ∑ μ ∈ P.support, (P.coeff μ : K) * (z ^ μ 0 * w ^ μ 1) := by
  simp [aeval_def, eval₂_eq', Fin.prod_univ_two]

private lemma w799126 (v : AbsoluteValue K ℝ) (n : ℤ) : v n ≤ |(n : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using v.apply_nat_le_self m

private lemma w274915 {x : ℝ} (hx : 0 ≤ x) {m a : ℕ} (h : m ≤ a) :
    x ^ m ≤ max x 1 ^ a :=
  (pow_le_pow_left₀ hx (le_max_left x 1) m).trans (pow_le_pow_right₀ (le_max_right x 1) h)

private lemma w868065 (v : AbsoluteValue K ℝ) (x : K) (n : ℕ) :
    max (v (x ^ n)) 1 = max (v x) 1 ^ n := by
  rw [map_pow]
  rcases le_total (v x) 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ (v.nonneg x) h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

private lemma w601935 (v : AbsoluteValue K ℝ) (z w : K) (a : ℕ) :
    1 ≤ max (v z) 1 ^ a * max (v w) 1 ^ a :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _))
    (one_le_pow₀ (le_max_right _ _))

private lemma w459181 (v : AbsoluteValue K ℝ) {P : MvPolynomial (Fin 2) ℤ} {a : ℕ}
    (hP : ∀ i, P.degreeOf i ≤ a) {μ : Fin 2 →₀ ℕ} (hμ : μ ∈ P.support) (z w : K) :
    v (z ^ μ 0 * w ^ μ 1) ≤ max (v z) 1 ^ a * max (v w) 1 ^ a := by
  rw [map_mul, map_pow, map_pow]
  exact mul_le_mul (w274915 (v.nonneg z) ((monomial_le_degreeOf 0 hμ).trans (hP 0)))
    (w274915 (v.nonneg w) ((monomial_le_degreeOf 1 hμ).trans (hP 1)))
    (pow_nonneg (v.nonneg w) _) (by positivity)

private lemma w300005 (v : AbsoluteValue K ℝ) {P : MvPolynomial (Fin 2) ℤ} {a : ℕ}
    {L : ℝ} (hL : 1 ≤ L) (hP : ∀ i, P.degreeOf i ≤ a) (hc : ∀ μ, |(P.coeff μ : ℝ)| ≤ L)
    (z w : K) :
    max (v (aeval ![z, w] P)) 1 ≤ ((a + 1) ^ 2 * L) * (max (v z) 1 ^ a * max (v w) 1 ^ a) := by
  have hM := w601935 v z w a
  have ha : (1 : ℝ) ≤ ((a : ℝ) + 1) ^ 2 := one_le_pow₀ (by simp)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hL) hM)
  rw [w877722]
  calc v (∑ μ ∈ P.support, (P.coeff μ : K) * (z ^ μ 0 * w ^ μ 1))
      ≤ ∑ μ ∈ P.support, v ((P.coeff μ : K) * (z ^ μ 0 * w ^ μ 1)) := v.sum_le _ _
    _ ≤ ∑ μ ∈ P.support, L * (max (v z) 1 ^ a * max (v w) 1 ^ a) := by
        gcongr with μ hμ
        rw [map_mul]
        exact mul_le_mul ((w799126 v _).trans (hc μ)) (w459181 v hP hμ z w)
          (v.nonneg _) (by linarith)
    _ = #P.support * L * (max (v z) 1 ^ a * max (v w) 1 ^ a) := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ((a + 1) ^ 2 * L) * (max (v z) 1 ^ a * max (v w) 1 ^ a) := by
        gcongr
        exact_mod_cast w797177 hP

private lemma w379054 {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) {P : MvPolynomial (Fin 2) ℤ} {a : ℕ} (hP : ∀ i, P.degreeOf i ≤ a)
    (z w : K) :
    max (v (aeval ![z, w] P)) 1 ≤ max (v z) 1 ^ a * max (v w) 1 ^ a := by
  have hM := w601935 v z w a
  refine max_le ?_ hM
  rw [w877722]
  rcases P.support.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty, map_zero]
    linarith
  refine (w573381.apply_sum_le_sup h).trans (sup'_le h _ fun μ hμ ↦ ?_)
  rw [map_mul, ← one_mul (_ ^ a * _)]
  exact mul_le_mul
    (IsNonarchimedean.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v) w573381)
    (w459181 v hP hμ z w) (v.nonneg _) zero_le_one

variable [AdmissibleAbsValues K]

private lemma w050081 (x : K) :
    (fun v : nonarchAbsVal ↦ max (v.val x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  exact (hasFiniteMulSupport hx).max (by simp [Function.HasFiniteMulSupport])

private lemma w551771 {x y u : K} {C : ℝ} (hC : 0 ≤ C)
    (w075085 : ∀ v ∈ archAbsVal (K := K), max (v x) 1 ≤ C * (max (v y) 1 * max (v u) 1))
    (hna : ∀ v ∈ nonarchAbsVal (K := K), max (v x) 1 ≤ max (v y) 1 * max (v u) 1) :
    mulHeight₁ x ≤ C ^ totalWeight K * (mulHeight₁ y * mulHeight₁ u) := by
  simp only [mulHeight₁_eq, totalWeight]
  rw [mul_mul_mul_comm, ← Multiset.prod_map_mul,
    ← finprod_mul_distrib (w050081 y) (w050081 u),
    ← mul_assoc, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  exact mul_le_mul (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) w075085)
    (finprod_le_finprod₀ (w050081 x) (fun _ ↦ by positivity)
      ((w050081 y).mul (w050081 u)) fun v ↦ hna v v.2)
    (finprod_nonneg fun _ ↦ by positivity) (Multiset.prod_map_nonneg fun _ _ ↦ by positivity)

theorem w955788 : w962444 := by
  intro K _ _ P a L z w hL hP hc
  have hC : (0 : ℝ) < ((a : ℝ) + 1) ^ 2 * L := by positivity
  have key := w551771 (x := aeval ![z, w] P) (y := z ^ a) (u := w ^ a) hC.le
    (fun v _ ↦ by simpa only [w868065] using w300005 v hL hP hc z w)
    (fun v w573381 ↦ by
      simpa only [w868065] using
        w379054 (isNonarchimedean v w573381) hP z w)
  have w463900 := log_le_log (mulHeight₁_pos _) key
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    NumberField.totalWeight_eq_finrank, ← logHeight₁_eq_log_mulHeight₁,
    ← logHeight₁_eq_log_mulHeight₁, ← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow,
    logHeight₁_pow] at w463900
  have hd : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
  rw [ht, ht, ht, div_le_iff₀ hd]
  have : (a * (logHeight₁ z / finrank ℚ K + logHeight₁ w / finrank ℚ K) +
      log (((a : ℝ) + 1) ^ 2 * L)) * finrank ℚ K =
      finrank ℚ K * log (((a : ℝ) + 1) ^ 2 * L) + (a * logHeight₁ z + a * logHeight₁ w) := by
    field_simp
    ring
  linarith

end w387988.w623502
