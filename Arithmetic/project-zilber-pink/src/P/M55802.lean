import Mathlib

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w608183.w646213
open Matrix Finset
variable {n : ℕ} {A B J V G θ P : Matrix (Fin n) (Fin n) ℝ} {m η : ℝ}

open scoped MatrixOrder in
theorem v485831 (h : P.PosDef) : ∃ S S' : Matrix (Fin n) (Fin n) ℝ, P = Sᵀ * S ∧ S * S' = 1 ∧ S' * S = 1 := by
  obtain ⟨S, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg
  have u : IsUnit S.det := by
    have := (isUnit_iff_isUnit_det _).1 h.isUnit
    rw [e, det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  exact ⟨S, S⁻¹, e, mul_nonsing_inv _ u, nonsing_inv_mul _ u⟩

open scoped Matrix.Norms.Frobenius
theorem w911380 (A B : Matrix (Fin n) (Fin n) ℝ) : (A * Bᵀ).trace = ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 := by
  rw [Fintype.sum_prod_type]; rfl
theorem w200110 (A : Matrix (Fin n) (Fin n) ℝ) : ‖A‖ ^ 2 = ∑ p : Fin n × Fin n, A p.1 p.2 ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
  simp
theorem w142498 (A : Matrix (Fin n) (Fin n) ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by rw [w200110, w911380]; simp only [sq]
theorem v015092 (A B : Matrix (Fin n) (Fin n) ℝ) : (A * Bᵀ).trace ≤ ‖A‖ * ‖B‖ :=
  (abs_le_of_sq_le_sq' (by rw [mul_pow, w200110, w200110, w911380]; exact sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)).2
theorem w536605 (A : Matrix (Fin n) (Fin n) ℝ) (i j) : |A i j| ≤ ‖A‖ :=
  abs_le_of_sq_le_sq (by rw [w200110]; exact single_le_sum (f := fun p : Fin n × Fin n => A p.1 p.2 ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (i, j)))
    (norm_nonneg _)
theorem w400744 (hm : n + 1 ≤ m) (h : ‖A‖ ^ 2 ≤ n) : ‖A‖ ≤ m := by nlinarith [sq_nonneg (‖A‖ - 1), n.cast_nonneg (α := ℝ)]
theorem v551004 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = n := by rw [w142498]; simp
theorem w938749 (hm : n + 1 ≤ m) (j : Jᵀ = -J) (t : θ = 1 + (2 : ℝ) • J ^ 2) (tt : θ * θ = 1)
    (g : G * Gᵀ = (1 + (2 : ℝ) • (J + V) ^ 2) * θ) (v : ‖V‖ ≤ 1) : ‖G * Gᵀ - 1‖ ≤ 6 * m ^ 2 * ‖V‖ := by
  have w684822 : θᵀ = θ := by rw [t, transpose_add, transpose_smul, transpose_pow, j, neg_sq, transpose_one]
  have t2 : ‖θ‖ ^ 2 = n := by rw [w142498, w684822, tt]; simp
  have w367541 : ‖J‖ ^ 2 ≤ n := by
    have a := v015092 (-θ) 1
    have b := congrArg trace t
    rw [transpose_one, mul_one, norm_neg, trace_neg] at a
    rw [trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at b
    rw [w142498, j, mul_neg, trace_neg, ← sq]
    nlinarith [v551004 (n := n), sq_nonneg (‖θ‖ - ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖)]
  have e : G * Gᵀ - 1 = (2 : ℝ) • ((J * V + V * J + V * V) * θ) := by
    rw [g, ← smul_mul_assoc, sub_eq_iff_eq_add, ← tt, ← add_mul, tt]
    congr 1
    rw [t]; simp only [two_smul]; noncomm_ring
  have a := w400744 hm w367541
  have b := w400744 hm t2.le
  have m1 : 1 ≤ m := le_trans (le_add_of_nonneg_left n.cast_nonneg) hm
  have c : ‖J * V + V * J + V * V‖ ≤ m * ‖V‖ + ‖V‖ * m + m * ‖V‖ :=
    norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le a le_rfl) (norm_mul_le_of_le le_rfl a)) (norm_mul_le_of_le (v.trans m1) le_rfl)
  rw [e, norm_smul, Real.norm_two]
  nlinarith [norm_mul_le_of_le c b]
theorem w217360 (h : ‖G * Gᵀ - 1‖ ≤ η) (B : Matrix (Fin n) (Fin n) ℝ) : ‖B * G‖ ^ 2 ≤ (1 + η) * ‖B‖ ^ 2 := by
  have a := (v015092 (B * (G * Gᵀ - 1)) B).trans (mul_le_mul_of_nonneg_right (norm_mul_le_of_le le_rfl h) (norm_nonneg _))
  rw [mul_sub, sub_mul, mul_one, trace_sub, ← w142498] at a
  rw [w142498, transpose_mul, ← mul_assoc, mul_assoc B]
  linarith
theorem w645167 (h : ‖G * Gᵀ - 1‖ ≤ η) (j : ℕ) : ‖G ^ j‖ ^ 2 ≤ (1 + η) ^ j * n := by
  have := (norm_nonneg _).trans h
  induction j with
  | zero => rw [pow_zero, pow_zero, v551004, one_mul]
  | succ j i => rw [pow_succ G, pow_succ' (1 + η), mul_assoc]; exact (w217360 h _).trans (by gcongr)
theorem small (h : ‖G * Gᵀ - 1‖ ≤ 1) (e : G = 1 + (3 : ℝ) • A) (k : ℕ) :
    ‖A ^ k‖ ≤ (5 / 6) ^ k * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul]
  | succ k i =>
    have a : ‖A ^ k * G‖ ≤ 3 / 2 * ‖A ^ k‖ := (abs_le_of_sq_le_sq' ((w217360 h _).trans (by nlinarith [sq_nonneg ‖A ^ k‖])) (by positivity)).2
    have b := norm_sub_le (A ^ k * G) (A ^ k)
    rw [show A ^ k * G - A ^ k = (3 : ℝ) • A ^ (k + 1) by rw [e, mul_add, mul_one, add_sub_cancel_left, mul_smul_comm, pow_succ],
      norm_smul, Real.norm_of_nonneg (by norm_num)] at b
    rw [pow_succ' (5 / 6 : ℝ), mul_assoc]
    linarith
theorem w663158 (hm : n + 1 ≤ m) (h : ‖G * Gᵀ - 1‖ ≤ η) (e : G = 1 + A) (t : A.trace = 0) : ‖A‖ ^ 2 ≤ η * m := by
  have a := (v015092 (G * Gᵀ - 1) 1).trans (mul_le_mul h (w400744 hm v551004.le) (norm_nonneg _) ((norm_nonneg _).trans h))
  rwa [transpose_one, mul_one, show G * Gᵀ - 1 = A * Aᵀ + A + Aᵀ by rw [e, transpose_add, transpose_one]; noncomm_ring,
    trace_add, trace_add, trace_transpose, t, add_zero, add_zero, ← w142498] at a
theorem w007073 (h : ‖A‖ ≤ 1) {w : ℕ → ℝ} (w579066 : w 0 = 0) (s : Finset ℕ) : ‖∑ k ∈ s, w k • A ^ k‖ ≤ (∑ k ∈ s, |w k|) * ‖A‖ := by
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  rcases k with _ | k
  · simp [w579066]
  · exact mul_le_mul_of_nonneg_left ((norm_pow_le' _ k.succ_pos).trans (pow_le_of_le_one (norm_nonneg _) h k.succ_ne_zero)) (abs_nonneg _)
theorem v054334 (h : P.PosDef) : ∃ φ : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ, (∀ A, (φ A).trace = A.trace) ∧
    (∀ A A', P * A' = Aᵀ * P → φ A' = (φ A)ᵀ) ∧ ∀ T : Matrix (Fin n) (Fin n) ℤ,
      (∀ k, ‖φ (T.map Int.cast) ^ k‖ ≤ (5 / 6) ^ k * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖) → IsNilpotent T := by
  obtain ⟨S, S', rfl, a, b⟩ := v485831 h
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ, ∀ A, φ A = S * (A * S') :=
    ⟨.ofLinearMap (LinearMap.mulLeft ℝ S ∘ₗ LinearMap.mulRight ℝ S') (by simpa using a) fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
      rw [← mul_assoc S' S, b, one_mul], fun _ => rfl⟩
  refine ⟨φ, fun A => by rw [hφ, trace_mul_comm, mul_assoc, b, mul_one], fun A A' e => ?_, fun T t => ?_⟩
  · have c : S'ᵀ * Sᵀ = 1 := by rw [← transpose_mul, a, transpose_one]
    have := congrArg (S'ᵀ * · * S') e
    simp only [← mul_assoc, c, one_mul] at this
    rw [hφ, hφ, transpose_mul, transpose_mul, ← mul_assoc, this, mul_assoc, a, mul_one]
  · obtain ⟨C, hC⟩ : ∃ C, C = ‖S'‖ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * ‖S‖ := ⟨_, rfl⟩
    have C0 : 0 ≤ C := by rw [hC]; positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (C + 1)⁻¹) (by norm_num : (5 / 6 : ℝ) < 1)
    refine ⟨k, Matrix.ext fun i j => Int.abs_lt_one_iff.1 ?_⟩
    have e : (Int.castRingHom ℝ).mapMatrix (T ^ k) = S' * φ (T.map Int.cast) ^ k * S := by
      rw [← map_pow φ, hφ, ← mul_assoc, b, one_mul, mul_assoc, b, mul_one, map_pow]; rfl
    have f := (w536605 _ i j).trans (norm_mul_le_of_le (norm_mul_le_of_le (le_refl ‖S'‖) (t k)) (le_refl ‖S‖))
    rw [← e] at f
    rw [lt_inv_comm₀ (by positivity) (by positivity), ← one_div, lt_div_iff₀ (by positivity)] at hk
    have g : |(((T ^ k) i j : ℤ) : ℝ)| < 1 := f.trans_lt (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 5 / 6) k])
    exact_mod_cast g

open Polynomial in
theorem w244202 (n : ℕ) : ∃ c : ℕ → ℚ, c 0 = 0 ∧ c 1 = 1 ∧ ∀ (u : ℕ → ℚ) (v : ℕ → ℕ → ℚ),
    (∀ t : ℕ, ∑ k ∈ range (n + 1), t.choose k * u k = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), t.choose k * (t.choose l * v k l)) →
    ∑ k ∈ range (n + 1), c k * u k = ∑ k ∈ range (n + 1), c k * v k 0 + ∑ k ∈ range (n + 1), c k * v 0 k := by
  obtain ⟨b, w277002, w747348, hb⟩ : ∃ b : ℕ → ℚ[X], b 0 = 1 ∧ b 1 = X ∧ ∀ t k : ℕ, (b k).eval (t : ℚ) = t.choose k :=
    ⟨fun k => C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k, by simp, by simp, fun t k => by
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]⟩
  refine ⟨fun k => (b k).derivative.eval 0, by simp [w277002], by simp [w747348], fun u v h => ?_⟩
  have e : ∑ k ∈ range (n + 1), b k * C (u k) = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), b k * (b l * C (v k l)) :=
    eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem Nat.cast_injective fun t => by
      simp only [Set.mem_setOf_eq, eval_finset_sum, eval_mul, eval_C, hb, h])
  have z : ∀ k, (b k).eval 0 = if k = 0 then 1 else 0 := fun k => by
    have := hb 0 k
    rcases k with _ | k <;> simpa using this
  have := congrArg (fun p : ℚ[X] => p.derivative.eval 0) e
  simpa [derivative_sum, eval_finset_sum, z, sum_add_distrib] using this
theorem w349983 (n : ℕ) : ∃ w : ℕ → ℤ, w 0 = 0 ∧ w 1 ≠ 0 ∧ ∀ (r : ℕ) (ad : (Fin r → ℚ) →ₗ[ℚ] Matrix (Fin r) (Fin r) ℚ)
    (N E : Matrix (Fin r) (Fin r) ℚ), N ^ n = 0 → E = ∑ k ∈ range (n + 1), (w k : ℚ) • N ^ k →
    (∀ (t : ℕ) x, (1 + N) ^ t * ad x = ad ((1 + N) ^ t *ᵥ x) * (1 + N) ^ t) → ∀ x, ad (E *ᵥ x) = E * ad x - ad x * E := by
  obtain ⟨c, c0, c1, hc⟩ := w244202 n
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) (range (n + 2)) c
  choose! w hw using hd
  simp only [eq_intCast, zsmul_eq_mul, mem_range] at hw
  refine ⟨w, by simpa [c0] using hw 0 (by omega), fun z => nonZeroDivisors.ne_zero d0 ?_, fun r ad N E z e h x => ?_⟩
  · have := hw 1 (by omega)
    rw [z, c1, mul_one] at this
    exact_mod_cast this.symm
  have p : ∀ t : ℕ, (1 + N) ^ t = ∑ k ∈ range (n + 1), (t.choose k : ℚ) • N ^ k := fun t => by
    rw [add_comm, (Commute.one_right N).add_pow]
    simp only [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ]
    exact (sum_subset (range_mono (by omega : t + 1 ≤ t + n + 1)) fun k _ a => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using a), Nat.cast_zero, zero_smul]).trans
      (sum_subset (range_mono (by omega)) fun k _ a => by rw [pow_eq_zero_of_le (by simp at a; omega) z, smul_zero]).symm
  have e' : E = (d : ℚ) • ∑ k ∈ range (n + 1), c k • N ^ k := by
    rw [e, smul_sum]
    exact sum_congr rfl fun k a => by rw [hw k (by simp at a; omega), mul_smul]
  rw [e', smul_mulVec, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  refine congrArg _ (eq_sub_of_add_eq' (Matrix.ext fun i j => ?_))
  have := hc (fun k => (N ^ k * ad x) i j) (fun k l => (ad (N ^ l *ᵥ x) * N ^ k) i j) fun t => by
    have := congrFun₂ (h t x) i j
    simpa only [p, sum_mul, sum_mulVec, smul_mulVec, map_sum, map_smul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
  simpa only [sum_mul, sum_mulVec, smul_mulVec, map_sum, map_smul, mul_sum, smul_mul_assoc, mul_smul_comm, pow_zero, mul_one, one_mulVec,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using this.symm
theorem w128964 {R : Type} [Ring R] [Algebra ℚ R] {N : R} {w : ℕ → ℚ} (z : N ^ n = 0) (w579066 : w 0 = 0) (w247127 : w 1 ≠ 0) :
    IsNilpotent (∑ k ∈ range (n + 1), w k • N ^ k) ∧ (∑ k ∈ range (n + 1), w k • N ^ k = 0 → N = 0) ∧
      ∑ k ∈ range (n + 1), w k • N ^ k ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (1 + N) ^ j} := by
  refine ⟨Commute.isNilpotent_sum (fun k _ => ?_) fun i j _ _ => ((Commute.pow_pow_self N i j).smul_left _).smul_right _, fun e => ?_,
    Submodule.sum_mem _ fun k a => Submodule.smul_mem _ _ ?_⟩
  · rcases k with _ | k
    · rw [w579066, zero_smul]; exact .zero
    · exact (IsNilpotent.pow_succ k ⟨n, z⟩).smul _
  · suffices ∀ j, N ^ (j + 1) = 0 → N = 0 from this n (pow_eq_zero_of_le n.le_succ z)
    intro j
    induction j with
    | zero => simp
    | succ j i =>
      refine fun a => i ((IsUnit.mk0 _ w247127).smul_eq_zero.1 ?_)
      have := congrArg (N ^ j * ·) e
      simp only [mul_sum, mul_smul_comm, ← pow_add, mul_zero] at this
      rw [← this]
      refine (sum_eq_single (s := range (n + 1)) (f := fun x => w x • N ^ (j + x)) 1 (fun k _ b => ?_) fun b => by rw [pow_eq_zero_of_le (by simp at b; omega) z, smul_zero]).symm
      rcases k with _ | k
      · rw [w579066, zero_smul]
      · rw [pow_eq_zero_of_le (by omega) a, smul_zero]
  · have : N ^ k = Polynomial.aeval (1 + N) ((Polynomial.X - Polynomial.C (1 : ℚ)) ^ k) := by simp
    rw [this, Polynomial.aeval_eq_sum_range' (n := n + 1) (by
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact mem_range.1 a)]
    exact Submodule.sum_mem _ fun j b => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, mem_range_succ_iff.1 b, rfl⟩)
theorem w907040 {N : Matrix (Fin n) (Fin n) ℚ} (h : IsNilpotent N) : N ^ n = 0 := by
  have := aeval_self_charpoly N
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] at this
  simpa using this
end w581521.w608183.w646213
