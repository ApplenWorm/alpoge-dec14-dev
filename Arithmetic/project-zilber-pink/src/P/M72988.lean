import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w023594
open Matrix Finset

variable {n n' : Type} [Fintype n] [Fintype n'] {G M M' N N' u u' : Matrix n n ℝ} {c c' : ℝ} {x y : n → ℝ}
def q (G : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ G *ᵥ x
def w544874 (G : Matrix n n ℝ) : Prop := Gᵀ = G ∧ ∀ x, x ≠ 0 → 0 < q G x
def v522024 (G M : Matrix n n ℝ) (c : ℝ) : Prop := ∀ x, q G (M *ᵥ x) ≤ c * q G x
def w325014 {F : Type} [CommRing F] (G M M' : Matrix n n F) : Prop := Mᵀ * G = G * M'
theorem w401246 : G.PosDef ↔ w544874 G := posDef_iff_dotProduct_mulVec
theorem w544874.o153732 (h : w544874 G) (x : n → ℝ) : 0 ≤ q G x := by
  by_cases z : x = 0
  · simp [q, z]
  · exact (h.2 x z).le
theorem w325014.v580090 (e : w325014 G M M') (x y : n → ℝ) : (M *ᵥ x) ⬝ᵥ G *ᵥ y = x ⬝ᵥ G *ᵥ M' *ᵥ y := by
  rw [mulVec_mulVec, ← e, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
theorem pull (K : Matrix n n' ℝ) (x y : n' → ℝ) : x ⬝ᵥ (Kᵀ * G * K) *ᵥ y = (K *ᵥ x) ⬝ᵥ G *ᵥ K *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
theorem w544874.v104270 (h : w544874 G) (x y : n → ℝ) : |x ⬝ᵥ G *ᵥ y| ≤ q G x + q G y := by
  have s : y ⬝ᵥ G *ᵥ x = x ⬝ᵥ G *ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, h.1, dotProduct_comm]
  have a := h.o153732 (x + y)
  have b := h.o153732 (x - y)
  have := h.o153732 x
  have := h.o153732 y
  simp only [q, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, s] at *
  rw [abs_le]; constructor <;> linarith
theorem v522024.mono (h : w544874 G) (a : v522024 G M c) (l : c ≤ c') : v522024 G M c' := fun x => (a x).trans (mul_le_mul_of_nonneg_right l (h.o153732 x))
theorem v522024.mul (a : v522024 G M c) (b : v522024 G N c') (l : 0 ≤ c) : v522024 G (M * N) (c * c') := fun x => by
  rw [← mulVec_mulVec, mul_assoc]; exact (a _).trans (mul_le_mul_of_nonneg_left (b x) l)
theorem v522024.v480196 (a : v522024 G M c) : v522024 G (-M) c := fun x => by simpa [q, neg_mulVec, mulVec_neg] using a x
section
variable {F : Type} [CommRing F] {G M M' N N' : Matrix n n F}
theorem w325014.mul (a : w325014 G M M') (b : w325014 G N N') : w325014 G (M * N) (N' * M') := by
  rw [w325014, transpose_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc]
theorem w325014.add (a : w325014 G M M') (b : w325014 G N N') : w325014 G (M + N) (M' + N') := by rw [w325014, transpose_add, add_mul, a, b, mul_add]
theorem w325014.smul (a : w325014 G M M') (s : F) : w325014 G (s • M) (s • M') := by rw [w325014, transpose_smul, smul_mul_assoc, a, mul_smul_comm]
theorem w325014.v480196 (a : w325014 G M M') : w325014 G (-M) (-M') := by simpa using a.smul (-1)
theorem w325014.v121055 (a : w325014 G M M') (b : w325014 G N N') : w325014 G (M - N) (M' - N') := by simpa only [sub_eq_add_neg] using a.add b.v480196
theorem w325014.v078602 {ι : Type} [Fintype ι] {A A' : ι → Matrix n n F} (a : ∀ i, w325014 G (A i) (A' i)) : w325014 G (∑ i, A i) (∑ i, A' i) := by
  rw [w325014, transpose_sum, Finset.sum_mul, Finset.mul_sum]; exact sum_congr rfl fun i _ => a i
theorem w325014.symm (h : Gᵀ = G) (a : w325014 G M M') : w325014 G M' M := by
  have := congrArg transpose a
  rw [transpose_mul, transpose_mul, h, transpose_transpose] at this
  exact this.symm
variable [DecidableEq n]
theorem w325014.v122109 : w325014 G 1 1 := by simp [w325014]
theorem w325014.pow (a : w325014 G M M') (k : ℕ) : w325014 G (M ^ k) (M' ^ k) := by
  induction k with
  | zero => simpa using w325014.v122109
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul a
theorem w325014.w455305 (a : w325014 G M M') (p : Polynomial F) : w325014 G (p.aeval M) (p.aeval M') := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_range, sum_range]
  exact w325014.v078602 fun i => (a.pow i).smul _
theorem w144029 [DecidableEq n'] {K : Matrix n n' F} {B : Matrix n' n' F} (e : M * K = K * B) (p : Polynomial F) :
    p.aeval M * K = K * p.aeval B := by
  have : ∀ k, M ^ k * K = K * B ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← pow_succ', pow_succ]
  simp only [Polynomial.aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, this]
end
variable [DecidableEq n]
theorem w544874.pull [DecidableEq n'] (h : w544874 G) {K : Matrix n n' ℝ} {Y : Matrix n' n ℝ} (e : Y * K = 1) : w544874 (Kᵀ * G * K) :=
  ⟨by rw [transpose_mul, transpose_mul, h.1, transpose_transpose, Matrix.mul_assoc], fun x z => (h.2 _ fun k => z (by
    rw [← one_mulVec x, ← e, ← mulVec_mulVec, k, mulVec_zero])).trans_eq (w023594.pull K x x).symm⟩
theorem v522024.pow (a : v522024 G M c) (l : 0 ≤ c) (k : ℕ) : v522024 G (M ^ k) (c ^ k) := by
  induction k with
  | zero => exact fun x => by simp
  | succ k ih => rw [pow_succ', pow_succ']; exact a.mul ih l
theorem w430569 {F : Type} [CommRing F] {M : Matrix n' n F} (h : ∀ x, M *ᵥ x = 0) : M = 0 :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem v522024.v665726 (h : w544874 G) (a : v522024 G M 0) : M = 0 := w430569 fun x => by_contra fun z => (h.2 _ z).not_ge (by simpa using a x)
open MatrixOrder in
theorem w544874.w022064 (h : w544874 G) : ∃ S S' : Matrix n n ℝ, S * S' = 1 ∧ S' * S = 1 ∧ G = Sᵀ * S := by
  obtain ⟨_, ⟨S, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (w401246.2 h).isStrictlyPositive
  exact ⟨_, _, S.mul_inv, S.inv_mul, e⟩
theorem w391106 {S S' : Matrix n n ℝ} (s : S * S' = 1) (e : w325014 (Sᵀ * S) M M') : (S * M * S')ᵀ = S * M' * S' := by
  have := congrArg (S'ᵀ * · * S') e
  simp only [← mul_assoc, ← transpose_mul S S', s, transpose_one, one_mul] at this
  rw [← this, mul_assoc _ S S', s, mul_one, transpose_mul, transpose_mul, mul_assoc]
theorem w342099 (S : Matrix n n ℝ) (x : n → ℝ) : q (Sᵀ * S) x = ∑ i, (S *ᵥ x) i ^ 2 := by
  simpa [q, dotProduct, sq] using pull (G := 1) S x x
theorem w544874.v840495 (h : w544874 G) (e : w325014 G M M') : 0 ≤ (M' * M).trace ∧ v522024 G M (M' * M).trace := by
  obtain ⟨S, S', s, s', rfl⟩ := h.w022064
  have t : (M' * M).trace = ∑ i, ∑ j, (S * M * S') i j ^ 2 := by
    rw [show M' * M = S' * ((S * M * S')ᵀ * (S * M * S') * S) by
      rw [w391106 s e]; simp only [← mul_assoc, mul_assoc _ S' S, s', one_mul, mul_one], trace_mul_comm, mul_assoc, s, mul_one, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (sq _).symm
  refine ⟨t ▸ by positivity, fun x => ?_⟩
  rw [w342099, w342099, t, Finset.sum_mul, show S *ᵥ M *ᵥ x = (S * M * S') *ᵥ S *ᵥ x by simp [mul_assoc, s']]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq _ _ _
theorem w544874.v246913 (h : w544874 G) (e : w325014 G M M') (z : (M' * M).trace ≤ 0) : M = 0 := v522024.v665726 h ((h.v840495 e).2.mono h z)
theorem w544874.w587943 (h : w544874 G) (e : w325014 G M M') : M'.trace = M.trace := by
  obtain ⟨S, S', s, s', rfl⟩ := h.w022064
  simpa only [trace_transpose, trace_mul_cycle S, s', one_mul] using (congrArg trace (w391106 s e)).symm
theorem w544874.w923541 (h : w544874 G) (e : w325014 G M M') (e' : w325014 G M N) : M' = N := (w401246.2 h).isUnit.mul_left_cancel ((Eq.symm e).trans e')
theorem w536605 (M : Matrix n n ℝ) (i j : n) : M i j = Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single j 1 := by simp
theorem w544874.w536605 (h : w544874 G) (a : v522024 G M c) (i j : n) : |(G * M) i j| ≤ G i i + c * G j j := by
  rw [w023594.w536605 (G * M), w023594.w536605 G i, w023594.w536605 G j, ← mulVec_mulVec]
  exact (h.v104270 _ _).trans (add_le_add le_rfl (a _))
theorem w544874.w058865 (h : w544874 G) (a : v522024 G M c) : |M.trace| ≤ Fintype.card n * (1 + c) := by
  obtain ⟨S, S', s, s', rfl⟩ := h.w022064
  have b : v522024 1 (S * M * S') c := fun x => by
    simpa [w342099, w342099 1, s, mul_assoc, q, dotProduct, sq] using (w342099 S _).symm.trans_le ((a (S' *ᵥ x)).trans_eq (congrArg _ (w342099 S _)))
  rw [← one_mul M, ← s', ← trace_mul_cycle]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => by
    simpa using (w401246.1 PosDef.one).w536605 b i i).trans_eq (nsmul_eq_mul _ _))
theorem w544874.v939934 (a : w325014 G u (-u)) (e : u * u = -1) : v522024 G u 1 := fun x => by
  rw [q, a.v580090, mulVec_mulVec x, neg_mul, e, neg_neg, one_mulVec, one_mul]; rfl
theorem w544874.v407508 (h : w544874 G) (a : w325014 G M M) (k : ℕ) (e : M ^ k * N = 0) : M * N = 0 := by
  induction k generalizing N with
  | zero => rw [pow_zero, one_mul] at e; rw [e, mul_zero]
  | succ k ih =>
    refine v522024.v665726 h fun x => ?_
    rw [q, ← mulVec_mulVec, a.v580090, mulVec_mulVec x, mulVec_mulVec x, ih (by rwa [← mul_assoc, ← pow_succ])]; simp
theorem w544874.v224196 (h : w544874 G) (a : w325014 G M M) (b : w325014 G M' M') (i : M * M = M) (i' : M' * M' = M') (e : (M + M') * N = 0) : M * N = 0 :=
  v522024.v665726 h fun x => by
    have := h.o153732 (M' *ᵥ N *ᵥ x)
    have z := congrArg (fun W => (N *ᵥ x) ⬝ᵥ G *ᵥ W *ᵥ x) e
    rw [q, b.v580090, mulVec_mulVec _ M' M', i'] at this
    rw [q, ← mulVec_mulVec, a.v580090, mulVec_mulVec _ M M, i]
    simp only [← mulVec_mulVec, add_mulVec, mulVec_add, dotProduct_add, zero_mulVec, mulVec_zero, dotProduct_zero] at z
    linarith
theorem w544874.v280951 (h : w544874 G) (a : w325014 G u u') (m : u' * u = u * u') (e : u * u = -1) : u' = -u := by
  have e' : u' * u' = -1 := h.w923541 (a.mul a) (by rw [e]; exact w325014.v122109.v480196)
  have s : w325014 G (u' + u) (u' + u) := by have := (a.symm h.1).add a; rwa [add_comm u] at this
  have k : (u' + u) * (u' + u) = (2 : ℝ) • (u * u' - 1) := by rw [add_mul, mul_add, mul_add, e, e', m]; module
  have k' : u * u' * (u * u') = 1 := by rw [mul_assoc, ← mul_assoc u', m, mul_assoc, ← mul_assoc, e, e']; simp
  have := (h.v840495 (s.mul s)).1
  refine eq_neg_of_add_eq_zero_left (h.v246913 s ?_)
  rw [k] at this ⊢
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, k', mul_one, one_mul, trace_smul, trace_sub, smul_eq_mul] at this ⊢
  linarith
theorem w544874.w127399 (h : w544874 G) (a : w325014 G M M) (l : 1 ≤ c) (t : (M * M).trace ≤ c ^ 2) (i : ℕ) : |M.charpoly.coeff i| ≤ (c * 2) ^ Fintype.card n := by
  have o := (h.v840495 a).2.mono h t
  obtain ⟨S, S', s, s', e⟩ := h.w022064
  have := Polynomial.coeff_bdd_of_roots_le (B := c) (RingHom.id ℝ) M.charpoly_monic (by
    rw [Polynomial.map_id, ← one_mul M, ← s', mul_assoc, charpoly_mul_comm]
    exact IsHermitian.splits_charpoly (w391106 s (e ▸ a))) M.charpoly_natDegree_eq_dim.le (fun z m => by
      obtain ⟨v, v0, w573381⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly M z).symm.trans (Polynomial.isRoot_of_mem_roots (by simpa using m)))
      have := o v
      rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec] at w573381
      rw [← w573381, q, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, ← sq] at this
      exact abs_le_of_sq_le_sq (le_of_mul_le_mul_right this (h.2 v v0)) (by linarith)) i
  rw [Polynomial.map_id, max_eq_left l] at this
  rw [mul_pow]
  exact this.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow _ _) (by positivity))
theorem w544874.w410811 [Nonempty n] (h : w544874 G) (d : G.det ^ 2 = 1) : ∃ w : n → ℤ, w ≠ 0 ∧ q G (fun i => w i) ≤ Fintype.card n * 4 := by
  obtain ⟨S, S', s, s', rfl⟩ := h.w022064
  let b := (Pi.basisFun ℝ n).map (toLin'OfInv s' s)
  have e : of b = Sᵀ := Matrix.ext fun i j => by simp [b]
  have d' : |S.det| = 1 := by
    rw [det_mul, det_transpose, ← sq, ← pow_mul, ← (by decide : Even (2 * 2)).pow_abs] at d
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by decide)).1 d
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨⟨x, m⟩, x0, hx⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b MeasureTheory.volume) (s := Metric.ball 0 2) (by simp) (convex_ball _ _) (by
      rw [ZSpan.volume_fundamentalDomain, e, det_transpose, d', Real.volume_pi_ball _ two_pos, ENNReal.ofReal_one, one_mul,
        Module.finrank_fintype_fun_eq_card, ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.pow_lt_pow_left Fintype.card_ne_zero (by norm_num))
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 m
  refine ⟨w, fun z => x0 (Subtype.ext (by simp [z])), (w342099 S _).trans_le ((sum_le_card_nsmul _ _ 4 fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))⟩
  have := (norm_le_pi_norm _ i).trans_lt (mem_ball_zero_iff.1 hx)
  rw [show (S *ᵥ fun i => (w i : ℝ)) i = (∑ j, w j • b j) i by simp [b, mulVec, dotProduct, mul_comm, Pi.single_apply], ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) this.le 2).trans_eq (by norm_num)
theorem w038768 {U : Matrix (n ⊕ n) (n ⊕ n) ℝ} (e : U * U = -1) (h : w544874 (-(J n ℝ * U))) : ∃ x y : Matrix n n ℝ, xᵀ = x ∧ y.PosDef ∧
    U = fromBlocks (x * y⁻¹) (-(y + x * y⁻¹ * x)) y⁻¹ (-(y⁻¹ * x)) := by
  rw [← fromBlocks_toBlocks U] at *
  generalize U.toBlocks₁₁ = A, U.toBlocks₁₂ = B, U.toBlocks₂₁ = C, U.toBlocks₂₂ = D at *
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at e
  simp only [J, fromBlocks_multiply, fromBlocks_neg, zero_mul, neg_mul, one_mul, zero_add, add_zero, neg_neg] at h
  have p : C.PosDef := (w401246.2 h).submatrix Sum.inl_injective
  have s := h.1
  rw [fromBlocks_transpose, fromBlocks_inj] at s
  have u := (isUnit_iff_isUnit_det C).1 p.isUnit
  have k : D = -(C * (A * C⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left (e.2.2.1.trans neg_zero), neg_mul, mul_nonsing_inv_cancel_right _ _ u, neg_neg]
  refine ⟨A * C⁻¹, C⁻¹, ?_, p.inv, ?_⟩
  · rw [transpose_mul, transpose_nonsing_inv, s.1, ← neg_neg Aᵀ, ← transpose_neg, s.2.1, k, neg_neg, nonsing_inv_mul_cancel_left _ _ u]
  · rw [nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← k, ← mul_assoc, eq_sub_of_add_eq e.1, sub_mul,
      mul_nonsing_inv_cancel_right _ _ u]
    simp
end w581521.w569026.w023594
