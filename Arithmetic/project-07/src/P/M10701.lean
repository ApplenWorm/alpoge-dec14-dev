module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

open Polynomial

namespace w070527

theorem w104693 (p : ℝ[X]) (a : ℝ) : p.rootMultiplicity a ≤ p.natDegree := by
  classical
  rw [← count_roots]
  exact (Multiset.count_le_card _ _).trans (card_roots' p)

theorem w488275 {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : a ≠ 0) :
    (X ^ q - C (a ^ q)).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 : eval a (derivative (X ^ q - C (a ^ q))) = 0 := h.2
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem w240937 {q : ℕ} (hq : 0 < q) {G : ℝ[X]} (hG : G ≠ 0) {a : ℝ}
    (ha : a ≠ 0) : (expand ℝ q G).rootMultiplicity a ≤ G.rootMultiplicity (a ^ q) := by
  obtain ⟨H, hGH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG (a ^ q)
  have w713276 : (X ^ q - C (a ^ q) : ℝ[X]) ≠ 0 := X_pow_sub_C_ne_zero hq _
  have w462571 : ∀ n : ℕ, ((X ^ q - C (a ^ q)) ^ n).rootMultiplicity a ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ w713276) w713276)]
      have := w488275 hq ha
      omega
  have w354342 : expand ℝ q G = (X ^ q - C (a ^ q)) ^ G.rootMultiplicity (a ^ q) * expand ℝ q H := by
    conv_lhs => rw [hGH]
    simp [map_mul, map_pow, map_sub, expand_X, expand_C]
  have w152520 : (expand ℝ q H).rootMultiplicity a = 0 := by
    refine rootMultiplicity_eq_zero fun hr => hH ?_
    rw [dvd_iff_isRoot]
    simpa [IsRoot, expand_eval] using hr
  have w728137 : (X ^ q - C (a ^ q)) ^ G.rootMultiplicity (a ^ q) * expand ℝ q H ≠ 0 := by
    rw [← w354342]
    exact (expand_ne_zero hq).2 hG
  rw [w354342, rootMultiplicity_mul w728137, w152520, add_zero]
  exact w462571 _

theorem w100203 {p : ℝ[X]} {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : a ≠ 0)
    (h : ∀ n n', p.coeff n ≠ 0 → p.coeff n' ≠ 0 → n ≡ n' [MOD q]) :
    q * p.rootMultiplicity a ≤ p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨t, ht, w714513⟩ : ∃ t, p.coeff t ≠ 0 ∧ ∀ d < t, p.coeff d = 0 :=
    ⟨p.natTrailingDegree, trailingCoeff_eq_zero.not.2 hp,
      fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd⟩
  obtain ⟨p₁, rfl⟩ := X_pow_dvd_iff.2 w714513
  have hp₁ : p₁ ≠ 0 := right_ne_zero_of_mul hp
  have hdvd : ∀ n, p₁.coeff n ≠ 0 → q ∣ n := by
    intro n hn
    have h1 : (X ^ t * p₁).coeff (n + t) ≠ 0 := by rwa [coeff_X_pow_mul]
    have h2 : n + t ≡ 0 + t [MOD q] := by simpa using h _ _ h1 ht
    exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' t h2)
  have w354342 : expand ℝ q (contract q p₁) = p₁ := by
    ext n
    rw [coeff_expand hq, coeff_contract hq.ne']
    split_ifs with w516914
    · rw [Nat.div_mul_cancel w516914]
    · by_contra w713276
      exact w516914 (hdvd n (Ne.symm w713276))
  have hG : contract q p₁ ≠ 0 := by
    intro h0
    apply hp₁
    rw [← w354342, h0, map_zero]
  have hm : (X ^ t * p₁).rootMultiplicity a = p₁.rootMultiplicity a := by
    rw [rootMultiplicity_mul hp, rootMultiplicity_eq_zero (by simp [IsRoot, ha]), zero_add]
  rw [hm, natDegree_mul (pow_ne_zero _ X_ne_zero) hp₁, natDegree_X_pow, ← w354342, natDegree_expand]
  calc q * (expand ℝ q (contract q p₁)).rootMultiplicity a
      ≤ q * (contract q p₁).natDegree :=
        Nat.mul_le_mul_left q ((w240937 hq hG ha).trans
          (w104693 _ _))
    _ = (contract q p₁).natDegree * q := Nat.mul_comm _ _
    _ ≤ t + (contract q p₁).natDegree * q := Nat.le_add_left _ _

theorem w984685 {f : w260135} {lam μ : ℚ} {n : ℕ}
    (hn : (v859438 f lam μ).coeff n ≠ 0) : ∃ m : Fin 2 →₀ ℕ, wt lam m = μ ∧ m 0 = n := by
  unfold v859438 at hn
  rw [finsetSum_coeff] at hn
  obtain ⟨m, hm, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_monomial] at w713276
  exact ⟨m, (Finset.mem_filter.1 hm).2, by
    by_contra h
    simp [h] at w713276⟩

theorem w333689 {f : w260135} {q : ℕ} (hq : 0 < q) {μ : ℚ} {n n' : ℕ}
    (hn : (v859438 f (1 / q) μ).coeff n ≠ 0) (hn' : (v859438 f (1 / q) μ).coeff n' ≠ 0) :
    n ≡ n' [MOD q] := by
  obtain ⟨m, hm, rfl⟩ := w984685 hn
  obtain ⟨m', hm', rfl⟩ := w984685 hn'
  have w190203 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : ((m 0 + q * m 1 : ℕ) : ℚ) = ((m' 0 + q * m' 1 : ℕ) : ℚ) := by
    unfold wt at hm hm'
    have := congrArg (fun x : ℚ => q * x) (hm.trans hm'.symm)
    push_cast
    field_simp at this
    linarith
  have e' : m 0 + q * m 1 = m' 0 + q * m' 1 := by exact_mod_cast e
  unfold Nat.ModEq
  rw [← Nat.add_mul_mod_self_left (m 0) q (m 1), e', Nat.add_mul_mod_self_left]

end w070527

open w070527 in
theorem w529921 : w383386 := by
  intro f q μ a _ hq ha
  have key :=
    w100203 (p := (v859438 f (1 / q) μ).map (algebraMap ℚ ℝ)) hq ha.ne'
      fun n n' hn hn' => by
        rw [coeff_map] at hn hn'
        exact w333689 hq (by simpa using hn) (by simpa using hn')
  rwa [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] at key

end w439130.v648205.w626428
