module
public import P.M72467

@[expose] public section

namespace w387988

open Polynomial

private lemma w168991 {L : Type} [Field L] [CharZero L] (A B a b : L) (h : RatFunc L)
    (hyp : RatFunc.C a + RatFunc.C b * RatFunc.X = w117578 A B h) :
    2 * (C a + C b * X) * h.denom ^ 2 =
      2 * (X ^ 3 + C A * X + C B) *
          (derivative h.num * h.denom - h.num * derivative h.denom) +
        (3 * X ^ 2 + C A) * h.num * h.denom := by
  apply RatFunc.algebraMap_injective L
  have hM : algebraMap L[X] (RatFunc L) h.denom ≠ 0 := by
    intro e
    exact h.denom_ne_zero (RatFunc.algebraMap_injective L (by rw [e, map_zero]))
  have key : h * algebraMap L[X] (RatFunc L) h.denom = algebraMap L[X] (RatFunc L) h.num := by
    have e := RatFunc.num_div_denom h
    rw [div_eq_iff hM] at e
    exact e.symm
  unfold w117578 w719564 w767112 at hyp
  field_simp at hyp
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]
  linear_combination hyp +
    (algebraMap L[X] (RatFunc L) h.denom * (3 * RatFunc.X ^ 2 + RatFunc.C A)) * key

private lemma w221221 {K : Type} [Field K] [CharZero K] (A B a b r : K) (N M : K[X])
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hcop : IsCoprime N M) (hM : M ≠ 0) (hr : M.IsRoot r)
    (E : 2 * (C a + C b * X) * M ^ 2 =
      2 * (X ^ 3 + C A * X + C B) * (derivative N * M - N * derivative M) +
        (3 * X ^ 2 + C A) * N * M) : False := by
  obtain ⟨M₁, hM₁, w392499⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd M hM r
  have hm : 0 < M.rootMultiplicity r := (rootMultiplicity_pos hM).2 hr
  obtain ⟨k, hk⟩ : ∃ k, M.rootMultiplicity r = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hk] at hM₁
  have w190203 : (X - C r : K[X]) ≠ 0 := X_sub_C_ne_zero r
  have hqr : (X - C r : K[X]).eval r = 0 := by simp
  have w140784 : M₁.eval r ≠ 0 := fun e => w392499 (dvd_iff_isRoot.2 e)
  have w271105 : N.eval r ≠ 0 := by
    obtain ⟨u, v, huv⟩ := hcop
    intro e
    have := congrArg (eval r) huv
    simp [eval_add, eval_mul, e, hr.eq_zero] at this
  have w069117 : derivative M = ((k : K[X]) + 1) * (X - C r) ^ k * M₁ +
      (X - C r) ^ (k + 1) * derivative M₁ := by
    rw [hM₁, derivative_mul, derivative_pow]
    simp
  have E₁ : 2 * (C a + C b * X) * (X - C r) ^ (k + 2) * M₁ ^ 2 =
      2 * (X ^ 3 + C A * X + C B) * (derivative N * (X - C r) * M₁ -
          N * ((k : K[X]) + 1) * M₁ - N * (X - C r) * derivative M₁) +
        (3 * X ^ 2 + C A) * N * (X - C r) * M₁ := by
    have h0 : (X - C r) ^ k * (2 * (C a + C b * X) * (X - C r) ^ (k + 2) * M₁ ^ 2 -
        (2 * (X ^ 3 + C A * X + C B) * (derivative N * (X - C r) * M₁ -
          N * ((k : K[X]) + 1) * M₁ - N * (X - C r) * derivative M₁) +
        (3 * X ^ 2 + C A) * N * (X - C r) * M₁)) = 0 := by
      rw [w069117, hM₁] at E
      linear_combination E
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ w190203))
  have hfr : (X ^ 3 + C A * X + C B : K[X]).IsRoot r := by
    have := congrArg (eval r) E₁
    simp only [eval_mul, eval_add, eval_sub, eval_pow, hqr, eval_ofNat, eval_natCast, eval_one,
      eval_C, eval_X] at this
    have h2 : (2 * ((k : K) + 1)) * (N.eval r * M₁.eval r) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero k)) (mul_ne_zero w271105 w140784)
    have : (2 * ((k : K) + 1)) * (N.eval r * M₁.eval r) * (r ^ 3 + A * r + B) = 0 := by
      linear_combination this
    have := (mul_eq_zero.1 this).resolve_left h2
    simpa [IsRoot] using this
  set f₁ := (X ^ 3 + C A * X + C B : K[X]) /ₘ (X - C r)
  have hf : (X - C r) * f₁ = X ^ 3 + C A * X + C B := mul_divByMonic_eq_iff_isRoot.2 hfr
  have hf' : (3 * X ^ 2 + C A : K[X]) = f₁ + (X - C r) * derivative f₁ := by
    have := congrArg derivative hf
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      derivative_add, derivative_X_pow] at this
    rw [this]
    norm_num
    exact (map_ofNat C 3).symm
  have E₂ : 2 * (C a + C b * X) * (X - C r) ^ (k + 1) * M₁ ^ 2 =
      2 * f₁ * (derivative N * (X - C r) * M₁ - N * ((k : K[X]) + 1) * M₁ -
          N * (X - C r) * derivative M₁) + (f₁ + (X - C r) * derivative f₁) * N * M₁ := by
    have h0 : (X - C r) * (2 * (C a + C b * X) * (X - C r) ^ (k + 1) * M₁ ^ 2 -
        (2 * f₁ * (derivative N * (X - C r) * M₁ - N * ((k : K[X]) + 1) * M₁ -
          N * (X - C r) * derivative M₁) + (f₁ + (X - C r) * derivative f₁) * N * M₁)) = 0 := by
      rw [← hf, hf'] at E₁
      linear_combination E₁
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left w190203)
  have w768587 : f₁.eval r = 0 := by
    have := congrArg (eval r) E₂
    simp only [eval_mul, eval_add, eval_sub, eval_pow, hqr, eval_ofNat, eval_natCast, eval_one,
      eval_C, eval_X] at this
    have h2 : (2 * (k : K) + 1) * (N.eval r * M₁.eval r) ≠ 0 :=
      mul_ne_zero (by
        have h3 : ((2 * k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast at h3
        exact h3) (mul_ne_zero w271105 w140784)
    have : (2 * (k : K) + 1) * (N.eval r * M₁.eval r) * f₁.eval r = 0 := by
      linear_combination this
    exact (mul_eq_zero.1 this).resolve_left h2
  have hd : 3 * r ^ 2 + A = 0 := by
    have := congrArg (eval r) hf'
    simp only [eval_mul, eval_add, eval_pow, hqr, eval_ofNat, eval_C, eval_X, w768587] at this
    linear_combination this
  have h0 : r ^ 3 + A * r + B = 0 := by simpa [IsRoot] using hfr
  exact hΔ (by linear_combination (27 * B - 18 * A * r) * h0 +
    (4 * A ^ 2 + 6 * A * r ^ 2 - 9 * B * r) * hd)

theorem w105195 : w384828 := by
  intro L _ _ A B a b h hΔ hyp
  have E := w168991 A B a b h hyp
  have w795580 : h.denom.natDegree = 0 := by
    by_contra w713276
    let φ := algebraMap L (AlgebraicClosure L)
    have hMb : (h.denom.map φ).degree ≠ 0 := by
      rw [degree_map]
      intro e
      exact w713276 (natDegree_eq_of_degree_eq_some e)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hMb
    have w870431 : 4 * φ A ^ 3 + 27 * φ B ^ 2 ≠ 0 := by
      have := (map_ne_zero φ).2 hΔ
      simpa [map_ofNat] using this
    refine w221221 (φ A) (φ B) (φ a) (φ b) r (h.num.map φ) (h.denom.map φ) w870431
      ((RatFunc.isCoprime_num_denom h).map (mapRingHom φ))
      (Polynomial.map_ne_zero h.denom_ne_zero) hr ?_
    have := congrArg (Polynomial.map φ) E
    simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      derivative_map] using this
  have hM1 : h.denom = 1 := Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom h) |>.1 w795580
  rw [hM1] at E
  simp only [one_pow, mul_one, derivative_one, mul_zero, sub_zero] at E
  by_cases hN : h.num = 0
  · rw [hN] at E
    simp only [derivative_zero, mul_zero, add_zero] at E
    refine ⟨?_, ?_⟩
    · simpa using congrArg (coeff · 0) E
    · simpa using congrArg (coeff · 1) E
  · exfalso
    set N := h.num
    have w029106 : (X ^ 3 + C A * X + C B : L[X]) ≠ 0 := by
      intro e
      have := congrArg natDegree e
      rw [natDegree_zero] at this
      have h3 : (X ^ 3 + C A * X + C B : L[X]).natDegree = 3 := by compute_degree!
      omega
    have h3 : (X ^ 3 + C A * X + C B : L[X]).natDegree = 3 := by compute_degree!
    have E' : 2 * (C a + C b * X) * N = derivative ((X ^ 3 + C A * X + C B) * N ^ 2) := by
      simp only [derivative_mul, derivative_pow, derivative_add, derivative_C, derivative_X,
        Nat.cast_ofNat, map_ofNat, mul_one]
      linear_combination N * E
    have hR : (derivative ((X ^ 3 + C A * X + C B) * N ^ 2)).natDegree = 2 * N.natDegree + 2 := by
      rw [natDegree_derivative, natDegree_mul w029106 (pow_ne_zero 2 hN), natDegree_pow, h3]
      omega
    have hL : (2 * (C a + C b * X) * N).natDegree ≤ 1 + N.natDegree := by
      refine (natDegree_mul_le).trans (Nat.add_le_add_right ?_ _)
      compute_degree
    rw [E', hR] at hL
    omega

end w387988
