import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.w555924
open Matrix Finset

variable {n j : ℕ}

theorem w814766 {C C' : Matrix (Fin n) (Fin j) ℝ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin j → ℝ) :
    x ⬝ᵥ (Cᵀ * A * C') *ᵥ y = (C *ᵥ x) ⬝ᵥ A *ᵥ C' *ᵥ y := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]

theorem spec {W : Matrix (Fin n) (Fin n) ℝ} (h : W.PosSemidef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), Uᵀ * U = 1 ∧ (∀ i, 0 ≤ d i) ∧ W = Uᵀ * diagonal d * U := by
  have e := h.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  have u := Unitary.coe_mul_star_self h.1.eigenvectorUnitary
  refine ⟨(h.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ, h.1.eigenvalues, ?_, h.eigenvalues_nonneg, ?_⟩
  · simpa [star_eq_conjTranspose] using u
  · simpa [star_eq_conjTranspose] using e

theorem v236714 {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) : ∃ C : Matrix (Fin n) (Fin n) ℝ, IsUnit C.det ∧ M = Cᵀ * 1 * C := by
  obtain ⟨U, d, -, p, e⟩ := spec h.posSemidef
  have e' : M = (diagonal (fun i => √(d i)) * U)ᵀ * 1 * (diagonal (fun i => √(d i)) * U) := by
    rw [transpose_mul, diagonal_transpose, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      ← Matrix.mul_assoc, e]
    simp [Real.mul_self_sqrt (p _)]
  refine ⟨_, isUnit_iff_ne_zero.2 fun z => h.det_pos.ne' ?_, e'⟩
  rw [e', det_mul, z, mul_zero]

theorem v547905 (s : Finset (Fin n)) {d : Fin n → ℝ} (p : ∀ i, 0 ≤ d i) : 1 + ∑ i ∈ s, d i ≤ ∏ i ∈ s, (1 + d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have := sum_nonneg (s := s) fun i _ => p i
    nlinarith [p a, mul_le_mul_of_nonneg_left ih (p a), mul_nonneg (p a) this]

theorem w462018 {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hN : N.PosSemidef) (x : Fin n → ℝ) {T δ : ℝ} (w744651 : 0 < T)
    (a : x ⬝ᵥ M *ᵥ x ≤ T) (b : T * δ ≤ x ⬝ᵥ N *ᵥ x) : (1 + δ) * M.det ≤ (M + N).det := by
  obtain ⟨C, c, e⟩ := v236714 hM
  obtain ⟨U, d, u, p, f⟩ := spec (hN.conjTranspose_mul_mul_same C⁻¹)
  rw [conjTranspose_eq_transpose_of_trivial] at f
  have e1 : M = (U * C)ᵀ * diagonal (fun _ => 1) * (U * C) := by
    rw [e, ← u, diagonal_one, transpose_mul]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have e2 : N = (U * C)ᵀ * diagonal d * (U * C) := by
    have : (U * C)ᵀ * diagonal d * (U * C) = Cᵀ * (Uᵀ * diagonal d * U) * C := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [this, ← f]
    have : Cᵀ * (C⁻¹ᵀ * N * C⁻¹) * C = (C⁻¹ * C)ᵀ * N * (C⁻¹ * C) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [this, nonsing_inv_mul _ c]; simp
  generalize U * C = V at e1 e2
  subst e2
  rw [e1] at a ⊢
  rw [w814766] at a b
  generalize V *ᵥ x = z at a b
  simp only [dotProduct, mulVec_diagonal, one_mul] at a b
  have k : T * δ ≤ T * ∑ i, d i := by
    rw [mul_sum]
    refine b.trans (sum_le_sum fun i _ => ?_)
    have := (single_le_sum (f := fun i => z i * z i) (fun i _ => mul_self_nonneg _) (mem_univ i)).trans a
    nlinarith [p i]
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  simp only [det_mul, det_transpose, det_diagonal, prod_const_one]
  have := v547905 univ p
  have := le_of_mul_le_mul_left k w744651
  nlinarith [mul_self_nonneg V.det]

theorem w220802 {Q S : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin j) ℝ} {T δ : ℝ} {u : Fin j → ℝ} (hQ : Q.PosDef)
    (hA : (Q * S).PosDef) (r : B.rank = j) (w744651 : 0 < T) (hT : (T • Q - Q * S).PosSemidef) (hu : (B *ᵥ u) ⬝ᵥ Q *ᵥ B *ᵥ u ≤ 1)
    (h : ∀ z, T ^ 2 * δ ≤ (S *ᵥ B *ᵥ u - B *ᵥ z) ⬝ᵥ Q *ᵥ (S *ᵥ B *ᵥ u - B *ᵥ z)) :
    (1 + δ) * (Bᵀ * Q * B).det ^ 2 ≤ (Bᵀ * (Q * S) * B).det * (Bᵀ * (Q * S⁻¹) * B).det := by
  have inj : Function.Injective B.mulVec := by
    have := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [show Module.finrank ℝ (LinearMap.range B.mulVecLin) = j from r] at this
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by simpa using this) : LinearMap.ker B.mulVecLin = ⊥)
  have hG := hQ.conjTranspose_mul_mul_same inj
  have h1 := hA.conjTranspose_mul_mul_same inj
  have sQ := hQ.1.eq
  have w975141 := hA.1.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hG h1 sQ w975141
  have uS : IsUnit S.det := isUnit_iff_ne_zero.2 fun z => hA.det_pos.ne' (by rw [det_mul, z, mul_zero])
  have up : ∀ v, v ⬝ᵥ (Q * S) *ᵥ v ≤ T * (v ⬝ᵥ Q *ᵥ v) := fun v => by
    simpa [sub_mulVec, smul_mulVec] using hT.dotProduct_mulVec_nonneg v
  have w536034 : Q * S * S⁻¹ = Q := mul_nonsing_inv_cancel_right _ _ uS
  have w753068 : S⁻¹ᵀ * (Q * S) = Q := by rw [← w975141, ← transpose_mul, w536034, sQ]
  have low : ∀ y, (S *ᵥ y) ⬝ᵥ Q *ᵥ S *ᵥ y ≤ T * (y ⬝ᵥ (Q * S) *ᵥ y) := fun y => by
    have a := hA.posSemidef.dotProduct_mulVec_nonneg (T • y - S *ᵥ y)
    have b := up (S *ᵥ y)
    have c : y ⬝ᵥ (Q * S) *ᵥ S *ᵥ y = (S *ᵥ y) ⬝ᵥ (Q * S) *ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, w975141, dotProduct_comm]
    rw [mulVec_mulVec y Q S] at b ⊢
    simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, c] at a
    refine le_of_mul_le_mul_left ?_ w744651
    linarith
  have u1 := isUnit_iff_ne_zero.2 h1.det_pos.ne'
  obtain ⟨K, k⟩ : ∃ K, Bᵀ * (Q * S) * B * K = Bᵀ * Q * B := ⟨_, mul_nonsing_inv_cancel_left _ _ u1⟩
  have w451517 : (Bᵀ * (Q * S) * B).det * K.det = (Bᵀ * Q * B).det := by rw [← det_mul, k]
  have w198964 : IsUnit K.det := isUnit_iff_ne_zero.2 fun z => hG.det_pos.ne' (by rw [← w451517, z, mul_zero])
  obtain ⟨E, e⟩ : ∃ E, S⁻¹ * B = B * K + E := ⟨S⁻¹ * B - B * K, by abel⟩
  have o : Bᵀ * (Q * S) * E = 0 := by
    have : Bᵀ * (Q * S) * (S⁻¹ * B) = Bᵀ * Q * B := by rw [← Matrix.mul_assoc, Matrix.mul_assoc Bᵀ, w536034]
    rw [e, Matrix.mul_add, ← Matrix.mul_assoc, k] at this
    simpa using this
  have o' : Eᵀ * (Q * S) * B = 0 := by
    have := congrArg transpose o
    rwa [transpose_mul, transpose_mul, w975141, transpose_transpose, transpose_zero, ← Matrix.mul_assoc] at this
  have s : Bᵀ * (Q * S⁻¹) * B = Kᵀ * (Bᵀ * (Q * S) * B) * K + Eᵀ * (Q * S) * E := by
    have : Bᵀ * (Q * S⁻¹) * B = (S⁻¹ * B)ᵀ * (Q * S) * (S⁻¹ * B) := by
      rw [transpose_mul, Matrix.mul_assoc Bᵀ S⁻¹ᵀ, w753068]; simp only [Matrix.mul_assoc]
    rw [this, e, transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc (Eᵀ * _), o',
      transpose_mul, Matrix.mul_assoc Kᵀ, Matrix.mul_assoc Kᵀ _ E, o]
    simp only [Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hM := h1.conjTranspose_mul_mul_same (B := K) (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 w198964))
  have hN := hA.posSemidef.conjTranspose_mul_mul_same E
  rw [conjTranspose_eq_transpose_of_trivial] at hM hN
  obtain ⟨x, rfl⟩ : ∃ x, u = K *ᵥ x := ⟨K⁻¹ *ᵥ u, by rw [mulVec_mulVec, mul_nonsing_inv _ w198964, one_mulVec]⟩
  have ex : S *ᵥ B *ᵥ K *ᵥ x - B *ᵥ x = -(S *ᵥ E *ᵥ x) := by
    have : S * (B * K + E) = B := by rw [← e, mul_nonsing_inv_cancel_left _ _ uS]
    conv_lhs => enter [2]; rw [← this]
    simp [← mulVec_mulVec, add_mulVec, mulVec_add]
  have d := w462018 hM hN x (δ := δ) w744651 (by rw [w814766, w814766]; nlinarith [up (B *ᵥ K *ᵥ x)]) (by
    have a := h x
    rw [ex, mulVec_neg, neg_dotProduct_neg] at a
    rw [w814766]
    refine le_of_mul_le_mul_left ?_ w744651
    nlinarith [low (E *ᵥ x)])
  rw [← s, det_mul, det_mul, det_transpose] at d
  rw [← w451517]
  nlinarith [mul_le_mul_of_nonneg_left d h1.det_pos.le]

def v522024 (Q A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ r ^ 2 * (v ⬝ᵥ Q *ᵥ v)

theorem w743330 {C : Matrix (Fin n) (Fin n) ℝ} (c : IsUnit C.det) (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    v522024 (Cᵀ * 1 * C) A r ↔ ∀ w, ∑ i, ((C * A * C⁻¹) *ᵥ w) i ^ 2 ≤ r ^ 2 * ∑ i, w i ^ 2 := by
  have e : ∀ x : Fin n → ℝ, x ⬝ᵥ (Cᵀ * 1 * C) *ᵥ x = ∑ i, (C *ᵥ x) i ^ 2 := fun x => by
    rw [w814766, one_mulVec]; simp only [dotProduct, sq]
  simp only [v522024, e]
  refine ⟨fun h w => ?_, fun h v => ?_⟩
  · simpa only [mulVec_mulVec, mul_nonsing_inv _ c, one_mulVec, Matrix.mul_assoc] using h (C⁻¹ *ᵥ w)
  · simpa only [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ c] using h (C *ᵥ v)

theorem v738330 {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {ρ : ℝ} (w575353 : 0 < ρ) (r1 : ρ ≤ 1) :
    ∃ (T : Finset (Fin n × Fin n → ℕ)) (U : (Fin n × Fin n → ℕ) → Set (Matrix (Fin n) (Fin n) ℝ)), (∀ i, IsOpen (U i)) ∧
      (∀ p, v522024 Q p 1 → ∃ i ∈ T, p ∈ U i) ∧ (∀ i, ∀ p ∈ U i, ∀ q ∈ U i, v522024 Q (p - q) ρ) ∧
      (T.card : ℝ) ≤ (4 * (n + 1) / ρ) ^ (n ^ 2 + 1) := by
  obtain ⟨C, u, rfl⟩ := v236714 hQ
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (n + 1) / ρ := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by rw [hc, le_div_iff₀ w575353]; linarith
  have cr : c * ρ = n + 1 := by rw [hc]; field_simp
  refine ⟨Fintype.piFinset fun _ => range (⌊3 * c⌋₊ + 1),
    fun k => {p | ∀ a : Fin n × Fin n, |((C * p * C⁻¹) a.1 a.2 + 1) * (3 * c / 2) - k a - 1 / 2| < 3 / 4}, fun k => ?_, fun p h => ?_,
    fun k p hp q hq => ?_, ?_⟩
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun a => isOpen_lt ?_ continuous_const
    have : Continuous fun p : Matrix (Fin n) (Fin n) ℝ => (C * p * C⁻¹) a.1 a.2 :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem _ _
    exact ((((this.add continuous_const).mul continuous_const).sub continuous_const).sub continuous_const).abs
  · rw [w743330 u] at h
    have b : ∀ i j, |(C * p * C⁻¹) i j| ≤ 1 := fun i j => by
      have a := h (Pi.single j 1)
      have s := single_le_sum (f := fun i => ((C * p * C⁻¹) *ᵥ Pi.single j 1) i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
      have t : ∑ i, (Pi.single j 1 : Fin n → ℝ) i ^ 2 = 1 := by simp [Pi.single_apply]
      rw [t] at a
      simpa using s.trans a
    refine ⟨fun a => ⌊((C * p * C⁻¹) a.1 a.2 + 1) * (3 * c / 2)⌋₊, Fintype.mem_piFinset.2 fun a => ?_, fun a => ?_⟩ <;>
      obtain ⟨l, l'⟩ := abs_le.1 (b a.1 a.2)
    · exact mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by nlinarith)))
    · have x := Nat.floor_le (show 0 ≤ ((C * p * C⁻¹) a.1 a.2 + 1) * (3 * c / 2) by nlinarith)
      have y := Nat.lt_floor_add_one (((C * p * C⁻¹) a.1 a.2 + 1) * (3 * c / 2))
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · refine (w743330 u _ _).2 fun w => ?_
    have b : ∀ i j, (C * (p - q) * C⁻¹) i j ^ 2 ≤ (1 / c) ^ 2 := fun i j => by
      obtain ⟨x, x'⟩ := abs_lt.1 (hp (i, j))
      obtain ⟨y, y'⟩ := abs_lt.1 (hq (i, j))
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      dsimp only at x x' y y'
      refine sq_le_sq' ?_ ?_
      · rw [neg_le, le_div_iff₀ (by linarith)]; linarith
      · rw [le_div_iff₀ (by linarith)]; linarith
    have w579066 : 0 ≤ ∑ i, w i ^ 2 := by positivity
    have : ∀ i, ((C * (p - q) * C⁻¹) *ᵥ w) i ^ 2 ≤ n * (1 / c) ^ 2 * ∑ i, w i ^ 2 := fun i =>
      (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ((sum_le_sum fun j _ => b i j).trans (by simp)) w579066)
    refine (sum_le_sum fun i _ => this i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← sq, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) w579066
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  · rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_prod, Fintype.card_fin, mul_div_assoc, ← hc, ← sq]
    push_cast
    have := Nat.floor_le (show 0 ≤ 3 * c by linarith)
    exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))

open Polynomial in
theorem w564936 (N : Matrix (Fin n) (Fin n) ℤ) {H : ℕ} (h : ∀ i j, |N i j| ≤ H) {M : ℕ} (m : n * H ≤ M) (w066881 : 2 ≤ M) (i : ℕ) :
    |N.charpoly.coeff i| ≤ (M ^ n * M ^ n : ℕ) := by
  have b := coeff_bdd_of_roots_le (B := M) (Int.castRingHom ℂ) N.charpoly_monic (IsAlgClosed.splits _)
    (N.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)).le (fun z hz => ?_) i
  · rw [coeff_map, max_eq_left (by exact_mod_cast one_le_two.trans w066881), eq_intCast, Complex.norm_intCast] at b
    have : n.choose (n / 2) ≤ M ^ n := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_left w066881 _)
    have c : (|N.charpoly.coeff i| : ℝ) ≤ (M ^ n * M ^ n : ℕ) := b.trans (by push_cast; gcongr; exact_mod_cast this)
    exact_mod_cast c
  · have r := isRoot_of_mem_roots hz
    rw [← charpoly_map, IsRoot, eval_charpoly] at r
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 r
    rw [sub_mulVec, sub_eq_zero] at e
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
    rw [← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have : (z • v) a = ∑ k, (N a k : ℂ) * v k := by simpa [mulVec, dotProduct, diagonal_apply] using congrFun e a
    rw [this]
    refine (norm_sum_le_of_le _ (n := fun _ => (H : ℝ) * ‖v‖) fun k _ => ?_).trans ?_
    · rw [norm_mul, Complex.norm_intCast]
      exact mul_le_mul (by exact_mod_cast h a k) (norm_le_pi_norm v k) (norm_nonneg _) H.cast_nonneg
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) (norm_nonneg _)

open Polynomial in
theorem w982158 {R M : ℕ} (T : Matrix (Fin n) (Fin n) ℚ) (l : n ≤ R) (w588463 : 1 ≤ R) (h : ∀ i j, (T i j).den ≤ R ∧ |(T i j).num| ≤ R)
    (m : R * R * R.factorial ≤ M) (w066881 : 2 ≤ M) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ (M ^ (3 * R) : ℕ)) ∧ P.eval₂ (Int.castRingHom _) T = 0 := by
  have q0 := R.factorial_pos
  have w269440 : ∀ i j, (T i j).den ∣ R.factorial := fun i j => Nat.dvd_factorial (T i j).den_pos (h i j).1
  generalize R.factorial = q at m q0 w269440
  choose a ha using w269440
  let N : Matrix (Fin n) (Fin n) ℤ := of fun i j => (T i j).num * a i j
  have dg := N.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)
  have w654380 : q ≤ M := (Nat.le_mul_of_pos_left _ (by positivity)).trans m
  refine ⟨N.charpoly.comp (C (q : ℤ) * X), ?_, ?_, fun i => ?_, ?_⟩
  · rw [Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q0.ne'))]
    exact N.charpoly_monic.ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge n i with hi | hi
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, abs_zero]; positivity
    have b := w564936 N (H := R * q) (fun i j => by
      have : a i j ≤ q := Nat.le_of_dvd q0 (Dvd.intro_left _ (ha i j).symm)
      simp only [N, of_apply, abs_mul, Nat.abs_cast, Nat.cast_mul]
      exact mul_le_mul (h i j).2 (by exact_mod_cast this) (by positivity) (by positivity))
      ((Nat.mul_le_mul_right _ l).trans (by rwa [← mul_assoc])) w066881 i
    have c : M ^ n * M ^ n * q ^ i ≤ M ^ (3 * R) := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w654380 i)).trans (by
      rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
    rw [abs_mul, abs_pow, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right b (by positivity)).trans (by exact_mod_cast c)
  · rw [← RingHom.eq_intCast' (algebraMap ℤ _), ← aeval_def, aeval_comp]
    have e : aeval T (C (q : ℤ) * X) = (Algebra.ofId ℤ ℚ).mapMatrix N := by
      ext i j
      have : (q : ℚ) = (T i j).den * a i j := by exact_mod_cast ha i j
      simp [N, ← nsmul_eq_mul]
      rw [nsmul_eq_mul, this, ← Rat.mul_den_eq_num]; ring
    rw [e, aeval_algHom_apply, aeval_self_charpoly, map_zero]

end w399838.w555924
