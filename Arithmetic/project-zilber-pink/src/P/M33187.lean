import P.M30037

set_option autoImplicit false
noncomputable section
namespace w399838.W
open Polynomial Finset
variable {ι : Type} {a b : ℕ} {P Q : (MvPolynomial ι ℤ)[X]}
def w381933 (a : ℕ) (P : (MvPolynomial ι ℤ)[X]) : Prop := P.natDegree ≤ a ∧ ∀ (H : ℤ) (v : ι → ℤ), 2 ≤ H → (∀ i, |v i| ≤ H) →
  ∀ s, |MvPolynomial.eval v (P.coeff s)| ≤ H ^ a
theorem w381933.le (h : w381933 a P) (l : a ≤ b) : w381933 b P := ⟨h.1.trans l, fun H v p q s => (h.2 H v p q s).trans (pow_le_pow_right₀ (by omega) l)⟩
theorem w381933.v480196 (h : w381933 a P) : w381933 a (-P) := ⟨by simpa using h.1, fun H v p q s => by simpa using h.2 H v p q s⟩
theorem w629716 : w381933 a (0 : (MvPolynomial ι ℤ)[X]) := ⟨by simp, fun H v p _ s => by simpa using pow_nonneg (by omega) a⟩
theorem w620860 : w381933 0 (1 : (MvPolynomial ι ℤ)[X]) := ⟨by simp, fun H v p _ s => by rw [coeff_one]; split_ifs <;> simp⟩
theorem w416327 (i : ι) (k : ℕ) : w381933 (k + 1) (C (.X i) * X ^ k) := ⟨(natDegree_C_mul_X_pow_le _ _).trans k.le_succ, fun H v p q s => by
  rw [coeff_C_mul_X_pow]; split_ifs
  exacts [by simpa using (q i).trans (le_self_pow₀ (by omega) k.succ_ne_zero), by simpa using pow_nonneg (by omega) _]⟩
theorem w398094 (i : ι) : w381933 1 (C (.X i)) := by simpa using w416327 i 0
theorem v564028 {H : ℤ} (p : 2 ≤ H) (n : ℕ) : ((n + 1 : ℕ) : ℤ) ≤ H ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two p n)
theorem w381933.mul (h : w381933 a P) (h' : w381933 b Q) : w381933 (a + b + (a + b)) (P * Q) := by
  have d := natDegree_mul_le.trans (add_le_add h.1 h'.1)
  refine ⟨d.trans le_self_add, fun H v p q s => ?_⟩
  rcases lt_or_ge (a + b) s with l | l
  · rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt l), map_zero, abs_zero]; positivity
  rw [coeff_mul, map_sum, pow_add]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (H ^ (a + b)) fun x _ => ?_).trans ?_)
  · rw [map_mul, abs_mul, pow_add]; exact mul_le_mul (h.2 H v p q _) (h'.2 H v p q _) (abs_nonneg _) (by positivity)
  · rw [Nat.card_antidiagonal, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((v564028 p s).trans (pow_le_pow_right₀ (by omega) l)) (by positivity)
theorem w381933.pow (h : w381933 a P) (k : ℕ) : w381933 (4 ^ k * a) (P ^ k) := by
  induction k with
  | zero => exact (pow_zero P).symm ▸ w620860.le (Nat.zero_le _)
  | succ k u => exact (pow_succ P k).symm ▸ (u.mul h).le (by rw [pow_succ]; nlinarith [Nat.one_le_pow k 4 four_pos, Nat.zero_le a])
theorem w741778 (n : ℕ) {f : ℕ → (MvPolynomial ι ℤ)[X]} (h : ∀ j < n, w381933 a (f j)) : w381933 (n + a) (∑ j ∈ range n, f j) :=
  ⟨(natDegree_sum_le_of_forall_le _ _ fun j m => (h j (mem_range.1 m)).1).trans le_add_self, fun H v p q s => by
    rw [finset_sum_coeff, map_sum, pow_add]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j m => (h j (mem_range.1 m)).2 H v p q s).trans ?_)
    rw [card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 n.le_succ).trans (v564028 p n)) (by positivity)⟩
open w581521.w926680.w038461 in
theorem w488085 (n : ℕ) {p : (ℕ × ℕ) × Fin 4} (h : p ∈ (range n ×ˢ range n) ×ˢ univ) : w381933 (4 ^ n * (22 * n)) (w351761 n MvPolynomial.X p) := by
  have h1 := mem_range.1 (mem_product.1 (mem_product.1 h).1).1
  have h2 := mem_range.1 (mem_product.1 (mem_product.1 h).1).2
  have h3 : p.1.1 + p.1.2 + 1 + (n + 2 * (1 + 4 ^ n * (n + 2 * n))) ≤ 4 ^ n * (11 * n) := by
    have : 0 < 4 ^ n := by positivity
    generalize 4 ^ n = a at this
    nlinarith [Nat.le_mul_of_pos_left n this]
  refine w381933.le ?_ (show _ ≤ _ from (add_le_add h3 h3).trans_eq (by ring))
  unfold w351761 w136914 ev
  refine w381933.mul (w416327 _ _) (w741778 n fun k l => w381933.le (w381933.mul (w398094 _) (w381933.pow (w381933.v480196 (w741778 (a := 2 * n) n fun j m =>
    w381933.le (w416327 _ _) ?_)) k)) ?_)
  · omega
  · have := Nat.mul_le_mul_right (n + 2 * n) (Nat.pow_le_pow_right (n := 4) (by omega) l.le)
    linarith
end w399838.W
namespace w581521.w926680.w038461
open Matrix Polynomial Finset w399838.W
theorem _root_.w399838.W.w984598 {R ι : Type} [CommRing R] (s : Finset ι) (x : ι → R) (Z : R → Prop) (z : Z 0) (z' : ∀ a, Z a → Z (-a))
    (h : ∀ i ∈ s, Z (x i)) :
    ∃ r ≤ 2 ^ s.card, 0 < r ∧ ∃ T : w427199 r R, (∀ i j, Z (T i j)) ∧ Tᵀ = T ∧ T * T = diagonal fun _ => ∑ i ∈ s, x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, one_pos, 0, fun _ _ => z, rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, l, w575353, T, h0, h1, h2⟩ := ih fun i m => h i (mem_insert_of_mem m)
    refine ⟨r + r, by rw [card_insert_of_notMem ha]; omega, by omega,
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks T (x a • 1) (x a • 1) (-T)), fun i j => ?_, ?_, ?_⟩
    · have k : ∀ i j, Z ((x a • (1 : w427199 r R)) i j) := fun i j => by
        rw [smul_one_eq_diagonal, diagonal_apply]; split_ifs; exacts [h a (mem_insert_self a s), z]
      rw [reindex_apply, submatrix_apply]
      rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
      exacts [h0 i j, k i j, k i j, z' _ (h0 i j)]
    · simp [transpose_reindex, fromBlocks_transpose, h1]
    · have : fromBlocks T (x a • 1) (x a • 1) (-T) * fromBlocks T (x a • 1) (x a • 1) (-T) =
          (∑ i ∈ insert a s, x i ^ 2) • (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) := by
        rw [← smul_one_eq_diagonal] at h2
        rw [fromBlocks_multiply, sum_insert ha, ← fromBlocks_one, fromBlocks_smul]
        congr 1 <;> simp [h2, smul_smul, add_smul, sq, add_comm]
      rw [reindex_apply, submatrix_mul_equiv, this, smul_one_eq_diagonal, submatrix_diagonal_equiv]
      rfl
theorem _root_.w399838.W.w946412 (m : ℕ) : ∃ c ≤ (4 * m + 1) * (m + 1) * (4 ^ (m + 1) * (22 * (m + 1)) + 1) + 4 ^ (m + 1) * (22 * (m + 1)),
    ∃ r ≤ 2 ^ ((m + 1) * (m + 1) * 4), 0 < r ∧ ∀ (β : w427199 m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
      0 < x.re ∧ x.re ≤ N) → ∃ (T : w427199 r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
        (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
        (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β := by
  obtain ⟨r, w072722, w575353, T, w744651, T1, w074002⟩ := w984598 ((range (m + 1) ×ˢ range (m + 1)) ×ˢ univ) (w351761 (m + 1) (MvPolynomial.X (R := ℤ))) _ w629716
    (fun _ => w381933.v480196) fun _ => w488085 _
  generalize 4 ^ (m + 1) * (22 * (m + 1)) = e at w744651
  refine ⟨_, le_rfl, r, by simpa using w072722, w575353, fun β N h => ?_⟩
  obtain ⟨c, c0, c1, c2⟩ := v585129 β N h
  set E : ℤ[X] := ev (m + 1) fun j => c (2 * j) with hE
  set O : ℤ[X] := ev (m + 1) fun j => c (2 * j + 1) with hO
  have w456038 : aeval β (E - X * O) = 0 := by
    rw [← c2 (2 * (m + 1)) (by omega), w430807, hE, hO, ev, ev, mul_sum, map_sub, map_sum, map_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun j _ => ?_
    · rw [C_mul', map_smul, map_pow, aeval_X, (even_two_mul j).neg_pow]
    · rw [mul_left_comm, C_mul', map_smul, ← pow_succ', map_pow, aeval_X, (odd_two_mul_add_one j).neg_pow, smul_neg]
  have mp : ∀ p : ℤ[X], (aeval β p).map (Int.cast : ℤ → ℂ) = aeval (β.map (Int.cast : ℤ → ℂ)) (p.map (algebraMap ℤ ℂ)) :=
    fun p => by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Int.castRingHom ℂ).mapMatrix.toIntAlgHom β p).symm
  have w570428 : 1 ≤ N + 2 := by omega
  obtain ⟨q, q0, w087246, w105579⟩ := v585129 (aeval β O) ((N + 2) ^ (4 * m)) fun z hz => by
    haveI : Nontrivial (w427199 m ℂ) := by_contra fun s => by
      rw [not_nontrivial_iff_subsingleton] at s
      simp at hz
    rw [mp, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have z0 := spectrum.subset_polynomial_aeval _ ((E - X * O).map (algebraMap ℤ ℂ)) ⟨x, hx, rfl⟩
    rw [← mp, w456038, Matrix.map_zero _ Int.cast_zero, spectrum.zero_eq, Set.mem_singleton_iff] at z0
    obtain ⟨x1, w838305, w862646⟩ := h x hx
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = t := ⟨x.re, Complex.ext rfl x1⟩
    have w161593 : ∀ f : ℕ → ℕ, eval (t : ℂ) ((ev (m + 1) fun j => (f j : ℤ)).map (algebraMap ℤ ℂ)) =
        ((∑ j ∈ range (m + 1), f j * t ^ (2 * j) : ℝ) : ℂ) := fun f => by simp [ev, Polynomial.map_sum, eval_finset_sum]
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, eval_sub, eval_mul, eval_X, hE, hO, w161593] at z0
    simp only [hO, w161593, Complex.ofReal_re, Complex.ofReal_im, true_and] at w838305 w862646 ⊢
    have w617143 : ∑ j ∈ range (m + 1), (c (2 * j) : ℝ) * t ^ (2 * j) = t * ∑ j ∈ range (m + 1), c (2 * j + 1) * t ^ (2 * j) := by
      exact_mod_cast sub_eq_zero.1 z0
    refine ⟨(mul_pos_iff_of_pos_left w838305).1 (w617143.symm.ge.trans_lt' (sum_pos' (fun j _ => by positivity) ⟨0, by simp, by simpa using c0⟩)), ?_⟩
    have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
    refine le_trans (sum_le_card_nsmul _ _ ((N + 2 : ℝ) ^ m * (N + 2) ^ (2 * m)) fun j hj =>
      mul_le_mul ?_ ?_ (pow_pos w838305 _).le (by positivity)) ?_
    · exact_mod_cast (c1 _).trans (Nat.pow_le_pow_left (by omega) m)
    · exact (pow_le_pow_left₀ w838305.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by have := mem_range.1 hj; omega))
    · have : ((m + 1 : ℕ) : ℝ) ≤ (N + 2) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left (by omega) m)
      rw [card_range, nsmul_eq_mul, show 4 * m = m + (m + 2 * m) by omega]
      push_cast at this ⊢
      rw [pow_add, pow_add]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  choose a₀ a₁ a₂ a₃ ha using fun p : ℕ × ℕ => Nat.sum_four_squares (c (2 * p.1) * c (2 * p.2 + 1))
  let w : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) × Fin 4 → ℕ := Sum.elim (Sum.elim c q) fun p => ![a₀ p.1, a₁ p.1, a₂ p.1, a₃ p.1] p.2
  set H := (N + 2) ^ ((4 * m + 1) * (m + 1)) with hH
  have w668608 : ∀ k, q k ≤ H := fun k => (w087246 k).trans (by
    have : (N + 2) ^ (4 * m) + 1 ≤ (N + 2) ^ (4 * m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hH, pow_mul _ (4 * m + 1)]
    exact (Nat.pow_le_pow_left this m).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have cH : ∀ k, c k ≤ H := fun k => (c1 k).trans ((Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right w570428 (by nlinarith)))
  have w649723 : ∀ i, w i ≤ H := by
    rintro ((k | k) | ⟨p, s⟩)
    exacts [cH k, w668608 k, (Nat.pow_le_pow_iff_left two_ne_zero).1 (by
      have := ha p
      have := Nat.mul_le_mul (cH (2 * p.1)) (cH (2 * p.2 + 1))
      rw [sq H]
      fin_cases s <;> simp [w] <;> omega)]
  have H2 : 2 ≤ H := (Nat.le_add_left 2 N).trans (Nat.le_self_pow (by positivity) _)
  have HH : H ^ (e + 1) ≤ (N + 2) ^ ((4 * m + 1) * (m + 1) * (e + 1) + e) := by
    rw [hH, ← pow_mul]; exact Nat.pow_le_pow_right w570428 (Nat.le_add_right _ _)
  let φ := mapRingHom (MvPolynomial.eval fun i => (w i : ℤ))
  refine ⟨T.map φ, q 0, q0, (w668608 0).trans ((Nat.le_self_pow (by omega) H).trans HH), by rw [← transpose_map, T1],
    fun i j => ⟨natDegree_map_le.trans ((w744651 i j).1.trans (Nat.le_add_left _ _)), fun s => ?_⟩, ?_⟩
  · change |((T i j).map _).coeff s| ≤ _
    rw [coeff_map]
    · refine ((w744651 i j).2 H _ (by exact_mod_cast H2) (fun i => by rw [Nat.abs_cast]; exact_mod_cast w649723 i) s).trans ?_
      exact_mod_cast (Nat.pow_le_pow_right (by omega) (Nat.le_succ e)).trans HH
  set R : ℤ[X] := w136914 (m + 1) (fun k => c k) fun k => q k with hR
  have w475049 : aeval β (O * R - C (q 0 : ℤ)) = 0 := by
    have := w105579 (m + 1 + 1) (by omega)
    rw [sum_range_succ'] at this
    rw [← neg_eq_zero, ← this, ← map_neg, neg_sub', ← neg_mul, hR, w136914, ← hO, mul_sum, sub_neg_eq_add, map_add, map_sum, aeval_C,
      pow_zero, Algebra.algebraMap_eq_smul_one]
    congr 1
    exact sum_congr rfl fun k _ => by rw [mul_left_comm, C_mul', map_smul, ← pow_succ', map_pow, map_neg]
  have w303567 : φ (∑ p ∈ (range (m + 1) ×ˢ range (m + 1)) ×ˢ univ, w351761 (m + 1) MvPolynomial.X p ^ 2) = E * O * R ^ 2 := by
    have : ∀ p, φ (w351761 (m + 1) MvPolynomial.X p) = C (w (.inr p) : ℤ) * X ^ (p.1.1 + p.1.2) * R := fun p => by
      simp [φ, w351761, w136914, ev, hR, w, Polynomial.map_sum]
    rw [map_sum, hE, hO, ev, ev, sum_mul_sum, ← sum_product', sum_mul, sum_product]
    refine sum_congr rfl fun p _ => ?_
    have s := congrArg (fun n : ℕ => (C (n : ℤ) : ℤ[X])) (ha p)
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, map_add, map_pow, map_mul] at s
    simp only [map_pow, this, Fin.sum_univ_four, w, Sum.elim_inr, Matrix.cons_val]
    linear_combination (X ^ (2 * p.1) * X ^ (2 * p.2) * R ^ 2) * s
  rw [← Matrix.map_mul, w074002, diagonal_map (map_zero _), diagonal_map (map_zero _), w303567,
    show E * O * R ^ 2 = (E - X * O) * (O * R ^ 2) + (O * R - C (q 0 : ℤ)) * (X * (O * R + C (q 0 : ℤ))) + q 0 ^ 2 • X by
      simp only [map_natCast, nsmul_eq_mul, Nat.cast_pow]; ring,
    map_add, map_add, map_mul, w456038, map_mul _ (_ - _), w475049, zero_mul, zero_mul, zero_add, zero_add, map_nsmul, aeval_X]
end w581521.w926680.w038461
