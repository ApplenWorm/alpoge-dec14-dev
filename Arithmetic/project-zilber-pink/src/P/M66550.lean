import Mathlib
set_option autoImplicit false

noncomputable section
namespace w228282.w278384.w226555
open NumberField

theorem w281537 : ∀ n : ℕ, 0 < n → n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p k hp hk _
    rw [Nat.totient_prime_pow hp hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have w094685 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
    have hp2 := hp.two_le
    rw [Nat.add_sub_cancel, pow_succ]
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
    rw [show r + 2 - 1 = r + 1 by omega]
    set q := (r + 2) ^ j
    have e1 : q * (r + 2) = q * (r + 1) + q := by ring
    have e2 : q ≤ q * (r + 1) := Nat.le_mul_of_pos_right q (by omega)
    have w694113 : (q * (r + 1)) ^ 2 = (q * (r + 1)) * (q * (r + 1)) := by ring
    constructor
    · have w033666 : q * (r + 1) ≤ (q * (r + 1)) * (q * (r + 1)) := Nat.le_mul_self _
      rw [e1, w694113]
      omega
    · intro hodd
      have hr : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h; exact absurd (dvd_mul_left 2 q) hodd
        · exact h
      have w574061 : 2 ≤ q * (r + 1) := le_trans (by omega) (Nat.le_mul_of_pos_left (r + 1) w094685)
      have w033666 : 2 * (q * (r + 1)) ≤ (q * (r + 1)) * (q * (r + 1)) := Nat.mul_le_mul_right _ w574061
      rw [e1, w694113]
      omega
  · intro h; omega
  · intro _; simp
  · intro a b ha hb hab iha ihb _
    rw [Nat.totient_mul hab]
    obtain ⟨A1, A2⟩ := iha (by omega)
    obtain ⟨w971503, w643057⟩ := ihb (by omega)
    by_cases w536068 : 2 ∣ a
    · have h2b : ¬ 2 ∣ b := fun h2b => by
        have := Nat.dvd_gcd w536068 h2b
        rw [hab.gcd_eq_one] at this
        exact absurd this (by norm_num)
      refine ⟨?_, fun h => absurd (dvd_mul_of_dvd_left w536068 b) h⟩
      calc a * b ≤ (2 * a.totient ^ 2) * (b.totient ^ 2) := Nat.mul_le_mul A1 (w643057 h2b)
        _ = 2 * (a.totient * b.totient) ^ 2 := by ring
    · refine ⟨?_, fun h => ?_⟩
      · calc a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul (A2 w536068) w971503
          _ = 2 * (a.totient * b.totient) ^ 2 := by ring
      · have h2b : ¬ 2 ∣ b := fun h2b => h (dvd_mul_of_dvd_right h2b a)
        calc a * b ≤ a.totient ^ 2 * b.totient ^ 2 := Nat.mul_le_mul (A2 w536068) (w643057 h2b)
          _ = (a.totient * b.totient) ^ 2 := by ring

theorem w053241 {ι : Type*} [Fintype ι] (f g : ι → ℂ)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card ι → ∑ i, f i ^ m = ∑ i, g i ^ m) (t : ℂ) :
    ∏ i, (t + f i) = ∏ i, (t + g i) := by
  have hs : ∀ j : ℕ, j ≤ Fintype.card ι → MvPolynomial.aeval f (MvPolynomial.esymm ι ℂ j) =
      MvPolynomial.aeval g (MvPolynomial.esymm ι ℂ j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [MvPolynomial.esymm_zero]
      have w160708 := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum ι ℂ j)
      have eg := congrArg (MvPolynomial.aeval g) (MvPolynomial.mul_esymm_eq_sum ι ℂ j)
      simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at w160708 eg
      have key : (j : ℂ) * MvPolynomial.aeval f (MvPolynomial.esymm ι ℂ j) =
          (j : ℂ) * MvPolynomial.aeval g (MvPolynomial.esymm ι ℂ j) := by
        rw [w160708, eg]
        congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_filter.1 ha
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 ha'.1
        rw [ih a.1 ha'.2 (by omega)]
        congr 1
        simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
        exact h a.2 (by omega) (by omega)
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hj0.ne') key
  have key : ∀ F : ι → ℂ, ∏ i, (t + F i) = ∑ j ∈ Finset.range (Fintype.card ι + 1),
      MvPolynomial.aeval F (MvPolynomial.esymm ι ℂ j) * t ^ (Fintype.card ι - j) := by
    intro F
    have := congrArg (Polynomial.eval t) (Multiset.prod_X_add_C_eq_sum_esymm (Finset.univ.val.map F))
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_pow, Multiset.card_map, Finset.card_val, Finset.card_univ] at this
    rw [Finset.prod_eq_multiset_prod]
    simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    exact this
  rw [key f, key g]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hs j (by simp only [Finset.mem_range] at hj; omega)]

theorem w598898 {ι : Type*} [Fintype ι] (f g : ι → ℂ)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card ι → ∑ i, f i ^ m = ∑ i, g i ^ m) (i : ι) : ∃ j, g i = f j := by
  have e : ∀ (F : ι → ℂ) (m : ℕ), ∑ i, (-F i) ^ m = (-1) ^ m * ∑ i, F i ^ m := fun F m => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => neg_pow (F i) m
  have hn := w053241 (fun i => -f i) (fun i => -g i) (fun m h1 h2 => by
    show ∑ i, (-f i) ^ m = ∑ i, (-g i) ^ m
    rw [e f m, e g m, h m h1 h2]) (g i)
  have h0 : ∏ j, (g i + -g j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
  rw [← hn] at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h0
  exact ⟨j, by linear_combination hj⟩

theorem w771246 {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (X : 𝓞 K) :
    ((Algebra.trace ℤ (𝓞 K) (X ^ p) : ℤ) : ZMod p) = ((Algebra.trace ℤ (𝓞 K) X : ℤ) : ZMod p) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (RingOfIntegers.basis K),
    Algebra.trace_eq_matrix_trace (RingOfIntegers.basis K), map_pow]
  have key : ∀ N : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ,
      ((N.trace : ℤ) : ZMod p) = ((Int.castRingHom (ZMod p)).mapMatrix N).trace := by
    intro N
    simp [Matrix.trace]
  rw [key, key, map_pow, ZMod.trace_pow_card, ZMod.pow_card]

theorem w640960 {e : NNReal} (he : e ≠ 0) (h2 : 2 ≤ e) (z : WithZero (Multiplicative ℤ))
    (h : 1 < WithZeroMulInt.toNNReal he z) : 2 ≤ WithZeroMulInt.toNNReal he z := by
  have he1 : 1 < e := lt_of_lt_of_le one_lt_two h2
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  have w239117 : ∀ n : ℤ, WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := fun n => by
    show (if hx : WithZero.exp n = 0 then 0 else e ^ Multiplicative.toAdd (WithZero.unzero hx)) = e ^ n
    rw [dif_neg WithZero.exp_ne_zero]
    rfl
  have hl : 1 ≤ z.log := by
    by_contra hc
    have h1 : z ≤ WithZero.exp 0 := by
      rw [← WithZero.exp_log hz]
      exact WithZero.exp_le_exp.2 (by omega)
    have h3 := (WithZeroMulInt.toNNReal_strictMono he1).monotone h1
    rw [w239117, zpow_zero] at h3
    exact absurd h (not_lt.2 h3)
  have h3 := (WithZeroMulInt.toNNReal_strictMono he1).monotone
    (show WithZero.exp 1 ≤ z by rw [← WithZero.exp_log hz]; exact WithZero.exp_le_exp.2 hl)
  rw [w239117, zpow_one] at h3
  exact h2.trans h3

theorem w567488 {e : NNReal} (he : e ≠ 0) (he1 : 1 < e) (z : WithZero (Multiplicative ℤ))
    (h : WithZeroMulInt.toNNReal he z ≤ 1) : z ≤ 1 := by
  have := (WithZeroMulInt.toNNReal_strictMono he1).le_iff_le (a := z) (b := 1)
  rw [map_one] at this
  exact this.1 h

theorem w728294 {K : Type*} [Field K] [NumberField K] (w : FinitePlace K) (x : K) (h : 1 < w x) : 2 ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_def] at h ⊢
  have w573381 : Valued.v (FinitePlace.embedding w.maximalIdeal x) = w.maximalIdeal.valuation K x :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _
  rw [w573381] at h ⊢
  have := w640960 _ ?_ _ (by exact_mod_cast h)
  · exact_mod_cast this
  · have := HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    exact_mod_cast this

end w228282.w278384.w226555
