import Mathlib
import P.M62824
import P.M77948

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace w733392.M.w367814

open MvPolynomial w733392 w733392.M Finset

section
variable (k : Type) [CommRing k]

theorem w371795 (i : Fin 5) : e k (X i) = ![0, 0, w689860 k ^ 2 - w987438 k, 4 * (w689860 k * w987438 k - w891027 k),
    6 * (w689860 k * w891027 k - w987438 k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem w434258 (i : Fin 5) : h k (X i) = ![0, 0, 2 * w689860 k, 4 * w987438 k, 6 * w891027 k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem w037896 (i : Fin 5) : w511031 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [w511031, pderiv_X, Pi.single_apply]

theorem w505619 (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, w689860, w987438, w891027]

theorem w917688 (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, w689860, w987438, w891027]

theorem w452125 (i : Fin 5) : w511031 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [w511031, pderiv_X]

theorem w769092 (i : Fin 5) : D k (X i) = ![1, -(2 * X 1 ^ 2 * (2 * X 0 - 1)),
    X 1 * (X 2 ^ 2 - X 3) + X 1 * X 0 * (X 0 - 1), X 1 * (4 * (X 2 * X 3 - X 4)),
    X 1 * (6 * (X 2 * X 4 - X 3 ^ 2))] i := by
  fin_cases i
  · exact w394524 k
  · exact w730555 k
  · exact w598958 k
  · exact w496795 k
  · exact w902677 k

theorem w349602 (δ : Derivation k (w550267 k) (w550267 k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : w550267 k) = 0 := by
  rw [← Nat.cast_ofNat (R := w550267 k)]
  exact δ.map_natCast _

theorem v720774 (δ : Derivation k (w550267 k) (w550267 k)) : δ 2 = 0 := w349602 k δ 2
theorem w485701 (δ : Derivation k (w550267 k) (w550267 k)) : δ 4 = 0 := w349602 k δ 4
theorem w644158 (δ : Derivation k (w550267 k) (w550267 k)) : δ 6 = 0 := w349602 k δ 6

end

noncomputable def w656522 (i : ℕ) : Matrix (Fin 3) (Fin 3) (w550267 ℚ) := (w227202 ℚ).map ((D ℚ)^[i])

theorem w094222 (P Q : Matrix (Fin 3) (Fin 3) (w550267 ℚ)) :
    (P * Q).map (D ℚ) = P.map (D ℚ) * Q + P * Q.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem w418748 (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Matrix (Fin 3) (Fin 3) (w550267 ℚ)) :
    (∑ x ∈ s, F x).map (D ℚ) = ∑ x ∈ s, (F x).map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp [Matrix.sum_apply, map_sum]

theorem w502951 (c : ℕ) (P : Matrix (Fin 3) (Fin 3) (w550267 ℚ)) :
    (c • P).map (D ℚ) = c • P.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

theorem w783693 (i : ℕ) : (w656522 i).map (D ℚ) = w656522 (i + 1) := by
  refine Matrix.ext fun m k => ?_
  simp only [w656522, Matrix.map_apply, Function.iterate_succ_apply']

theorem w088224 (n : ℕ) :
    w637756 (n + 1) = ∑ w842588 ∈ antidiagonal n, n.choose w842588.1 • (w656522 w842588.1 * w637756 w842588.2) := by
  induction n with
  | zero =>
    refine Matrix.ext fun m k => ?_
    simp [w637756, w656522, Matrix.one_apply, apply_ite (D ℚ)]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => w656522 i * w637756 j) n]
    show (w637756 (n + 1)).map (D ℚ) + w637756 (n + 1) * w227202 ℚ = _
    rw [ih, w418748, Finset.sum_mul]
    simp only [w502951, w094222, w783693, smul_mul_assoc, w637756]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w842588 hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [mul_add, smul_add, Matrix.mul_assoc]
    abel

theorem w871253 (i j : ℕ) : ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) =
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have h0 := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h0
  have h := congrArg (fun t : ℕ => (t : ℚ)) h0
  push_cast at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem term (i j : ℕ) (x y : w550267 ℚ) :
    ((i + j).factorial : ℚ)⁻¹ • ((i + j).choose i • (x * y)) =
      ((i.factorial : ℚ)⁻¹ • x) * ((j.factorial : ℚ)⁻¹ • y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm, w871253]

theorem w669837 (n : ℕ) (z : w550267 ℚ) :
    (((n + 1).factorial : ℚ)⁻¹ • z) * ((n : w550267 ℚ) + 1) = ((n.factorial : ℚ)⁻¹) • z := by
  rw [show ((n : w550267 ℚ) + 1) = algebraMap ℚ (w550267 ℚ) (n + 1) by simp, mul_comm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem w491573 (k : Fin 3) (x : w550267 ℚ) :
    V ℚ k (D ℚ x) = D ℚ (V ℚ k x) + ∑ p : Fin 3, w227202 ℚ p k * V ℚ p x := by
  have ha : D ℚ (e ℚ x) - e ℚ (D ℚ x) = w234395 ℚ * h ℚ x := by
    have key : ⁅D ℚ, e ℚ⁆ = w234395 ℚ • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [w505619, w917688, w452125, w769092, v720774, w485701, w644158, w234395, w192082, w545725, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hb : D ℚ (h ℚ x) - h ℚ (D ℚ x) = -2 * w192082 ℚ * e ℚ x + 2 * w234395 ℚ * w511031 ℚ x := by
    have key : ⁅D ℚ, h ℚ⁆ = (-2 * w192082 ℚ) • e ℚ + (2 * w234395 ℚ) • w511031 ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [w505619, w917688, w452125, w769092, v720774, w485701, w644158, w234395, w192082, w545725, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hc : D ℚ (w511031 ℚ x) - w511031 ℚ (D ℚ x) = -(w192082 ℚ * h ℚ x) := by
    have key : ⁅D ℚ, w511031 ℚ⁆ = (-(w192082 ℚ)) • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [w505619, w917688, w452125, w769092, v720774, w485701, w644158, w234395, w192082, w545725, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  fin_cases k <;> simp [V, w227202, w279570, Fin.sum_univ_three]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination -hc

theorem w702714 (b : w550267 ℚ) (n : ℕ) : ∀ k : Fin 3, V ℚ k ((D ℚ)^[n] b) =
    ∑ m : Fin 3, ∑ w842588 ∈ antidiagonal n,
      n.choose w842588.1 • (w637756 w842588.1 m k * (D ℚ)^[w842588.2] (V ℚ m b)) := by
  induction n with
  | zero =>
    intro k
    simp [w637756, Matrix.one_apply]
  | succ n ih =>
    intro k
    have hp : ∀ m : Fin 3, ∑ w842588 ∈ antidiagonal (n + 1),
        (n + 1).choose w842588.1 • (w637756 w842588.1 m k * (D ℚ)^[w842588.2] (V ℚ m b)) =
        ∑ w842588 ∈ antidiagonal n, n.choose w842588.1 • (w637756 w842588.1 m k * (D ℚ)^[w842588.2 + 1] (V ℚ m b)) +
        ∑ w842588 ∈ antidiagonal n, n.choose w842588.2 • (w637756 (w842588.1 + 1) m k * (D ℚ)^[w842588.2] (V ℚ m b)) :=
      fun m => sum_antidiagonal_choose_succ_nsmul
        (fun i j => w637756 i m k * (D ℚ)^[j] (V ℚ m b)) n
    rw [Finset.sum_congr rfl fun m _ => hp m, Function.iterate_succ_apply', w491573, ih]
    simp only [ih, Fin.sum_univ_three, map_add, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w842588 hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [w637756, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Function.iterate_succ_apply', nsmul_eq_mul]
    ring

end w733392.M.w367814

namespace w733392.M

open MvPolynomial w733392 Finset w733392.M.w367814

theorem w769238 : w585534 := by
  intro k _ b
  have key : ⁅D k, e k⁆ = w234395 k • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [w505619, w917688, w452125, w769092, v720774, w485701, w644158, w234395, w192082, w545725, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem w419021 : w438868 := by
  intro k _ b
  have key : ⁅D k, h k⁆ = (-2 * w192082 k) • e k + (2 * w234395 k) • w511031 k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [w505619, w917688, w452125, w769092, v720774, w485701, w644158, w234395, w192082, w545725, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem w762946 : w341042 := by
  intro k _ b
  have key : ⁅D k, w511031 k⁆ = (-(w192082 k)) • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [w505619, w917688, w452125, w769092, v720774, w485701, w644158, w234395, w192082, w545725, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem w473179 : w565485 := by
  intro k _
  simp only [w374157, V, w645909, Matrix.det_fin_three, Matrix.of_apply]
  simp [w371795, w434258, w037896, v601280]
  ring

theorem w481015 : w036453 := by
  intro k _
  have hl := w394524 k
  have ha := w730555 k
  simp only [w575353, map_sub, Derivation.leibniz, smul_eq_mul, hl, ha]
  have h2 : D k (2 : w550267 k) = 0 := by
    have := (D k).map_natCast 2
    simpa using this
  have h1 : D k (1 : w550267 k) = 0 := (D k).map_one_eq_zero
  rw [h2, h1]
  ring

theorem w812971 : w723016 := by
  unfold w723016
  refine Matrix.ext fun m k => PowerSeries.ext fun j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, w760293, Matrix.of_apply, w098693,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add, map_sum,
    PowerSeries.coeff_mul_C, w637756]
  rw [w669837]
  simp only [Derivation.map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, smul_add,
    Finset.smul_sum, smul_mul_assoc]

theorem w534485 : w111495 := by
  unfold w111495
  refine Matrix.ext fun m k => PowerSeries.ext fun n => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [w760293, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, w917679,
    Matrix.map_apply]
  rw [w669837, w088224]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, w656522,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w842588 hij => ?_
  obtain ⟨i, j⟩ := w842588
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem w445493 : w383623 := by
  intro k b
  refine PowerSeries.ext fun n => ?_
  simp only [w098693, w917679, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, w760293,
    Matrix.of_apply, Derivation.map_smul]
  rw [w702714 b n k]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w842588 hij => ?_
  obtain ⟨i, j⟩ := w842588
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem w518423 : w791966 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [w760293, w637756]
  · simp [w760293, w637756, w227202, w279570]
  · simp [w760293, w637756, w227202, w279570, Matrix.mul_apply, Fin.sum_univ_three]
    rw [MvPolynomial.smul_eq_C_mul]
    have : (C (2⁻¹ : ℚ) : w550267 ℚ) * 2 = 1 := by
      rw [show (2 : w550267 ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (w192082 ℚ ^ 2) * this

theorem w187230 : w064955 :=
  ⟨w769238, w419021, w762946, w473179, w481015, w812971, w534485, w445493,
    w518423⟩

end w733392.M
