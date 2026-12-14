import Mathlib

set_option autoImplicit false
noncomputable section
namespace w810138.w107632
open Matrix Polynomial

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w338856 (z : ℂ) (w : κ → ℂ) : Matrix.scalar κ z *ᵥ w = z • w := by
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem w648953 (A : Matrix κ κ ℂ) (z : ℂ) : A.charpoly.eval z = 0 ↔ ∃ w : κ → ℂ, w ≠ 0 ∧ A *ᵥ w = z • w := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun w => and_congr Iff.rfl ?_
  rw [Matrix.sub_mulVec, w338856, sub_eq_zero, eq_comm]

theorem w936535 (S : Matrix κ κ ℤ) (p : Matrix κ κ ℝ) (r : ℚ)
    (h : p * (S.map (Int.cast : ℤ → ℝ) * p) = S.map (Int.cast : ℤ → ℝ) * p)
    (hr : (S.map (Int.cast : ℤ → ℝ) * p).trace = r) :
    ∃ y : ℤ, (y : ℝ) = (S.map (Int.cast : ℤ → ℝ) * p).trace := by
  set S' : Matrix κ κ ℂ := S.map (Int.castRingHom ℂ) with hS'
  set p' : Matrix κ κ ℂ := p.map Complex.ofRealHom with hp'
  have hm : (S.map (Int.cast : ℤ → ℝ) * p).map Complex.ofRealHom = S' * p' := by
    rw [Matrix.map_mul]
    congr 1
  have h' : p' * (S' * p') = S' * p' := by
    rw [← hm, hp', ← Matrix.map_mul, h]
  have hint : IsIntegral ℤ (S' * p').trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    refine IsIntegral.multiset_sum fun z hz => ?_
    by_cases h0 : z = 0
    · rw [h0]; exact isIntegral_zero
    obtain ⟨w, hw, hA⟩ := (w648953 _ z).1 ((Polynomial.mem_roots (S' * p').charpoly_monic.ne_zero).1 hz)
    have h1 : p' *ᵥ w = w := by
      have h2 : p' *ᵥ ((S' * p') *ᵥ w) = (S' * p') *ᵥ w := by rw [Matrix.mulVec_mulVec, h']
      rw [hA, Matrix.mulVec_smul] at h2
      exact smul_right_injective _ h0 h2
    rw [← Matrix.mulVec_mulVec, h1] at hA
    have h3 := (w648953 S' z).2 ⟨w, hw, hA⟩
    rw [hS', Matrix.charpoly_map, Polynomial.eval_map] at h3
    exact ⟨S.charpoly, S.charpoly_monic, h3⟩
  have w592256 : (S' * p').trace = algebraMap ℚ ℂ r := by
    rw [← hm, ← AddMonoidHom.map_trace Complex.ofRealHom, hr]
    simp
  rw [w592256, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hint
  obtain ⟨y, hy⟩ := hint
  refine ⟨y, ?_⟩
  rw [hr, ← hy]
  simp

theorem w733787 (T : Matrix κ κ ℝ) (B : (κ → ℝ) → ℝ) (R : ℝ) (hR : 0 ≤ R) (h0 : ∀ x, 0 ≤ B x)
    (h1 : ∀ x, B x = 0 → x = 0)
    (h2 : ∀ (a b : ℝ) x y, B (a • x - b • y) + B (b • x + a • y) = (a ^ 2 + b ^ 2) * (B x + B y))
    (h3 : ∀ x, B (T *ᵥ x) ≤ R ^ 2 * B x) (z : ℂ)
    (hz : (T.map Complex.ofRealHom).charpoly.eval z = 0) : ‖z‖ ≤ R := by
  obtain ⟨w, hw, hA⟩ := (w648953 _ z).1 hz
  set x : κ → ℝ := fun i => (w i).re with hx
  set y : κ → ℝ := fun i => (w i).im with hy
  have ex : T *ᵥ x = z.re • x - z.im • y := by
    ext i
    have := congrArg Complex.re (congrFun hA i)
    simpa [Matrix.mulVec, dotProduct, hx, hy] using this
  have w445233 : T *ᵥ y = z.im • x + z.re • y := by
    ext i
    have := congrArg Complex.im (congrFun hA i)
    simpa [Matrix.mulVec, dotProduct, hx, hy, add_comm] using this
  have hpos : 0 < B x + B y := by
    rcases (add_nonneg (h0 x) (h0 y)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hx0 := h1 x (by linarith [h0 x, h0 y])
      have hy0 := h1 y (by linarith [h0 x, h0 y])
      apply hw
      ext i
      exact Complex.ext (congrFun hx0 i) (congrFun hy0 i)
  have h4 := h2 z.re z.im x y
  rw [← ex, ← w445233] at h4
  have h5 : (z.re ^ 2 + z.im ^ 2) * (B x + B y) ≤ R ^ 2 * (B x + B y) := by
    rw [← h4, mul_add]; exact add_le_add (h3 x) (h3 y)
  have w911673 := le_of_mul_le_mul_right h5 hpos
  refine (pow_le_pow_iff_left₀ (norm_nonneg z) hR two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

theorem w242558 (T : Matrix κ κ ℤ) (R : ℝ) (hR : 1 ≤ R)
    (h : ∀ z : ℂ, (T.map (Int.castRingHom ℂ)).charpoly.eval z = 0 → ‖z‖ ≤ R) :
    ∃ (D k : ℕ) (U : Matrix κ κ ℤ), 0 < D ∧ (D : ℝ) ≤ (2 * R) ^ Fintype.card κ ∧ T * U = U * T ∧
      T ^ k * ((D : ℤ) • (1 : Matrix κ κ ℤ) - T * U) = 0 := by
  set χ := T.charpoly with hχ
  have w549795 : χ ≠ 0 := T.charpoly_monic.ne_zero
  set k := χ.natTrailingDegree with hk
  obtain ⟨q, hq⟩ : X ^ k ∣ χ :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have w190203 : q.coeff 0 = χ.coeff k := by rw [hq, ← Polynomial.coeff_X_pow_mul q k 0, zero_add]
  have ha : χ.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 w549795
  set a := χ.coeff k with w692773
  refine ⟨a.natAbs, k, aeval T (-(C a.sign * q.divX)), Int.natAbs_pos.2 ha, ?_, ?_, ?_⟩
  · have hb := Polynomial.coeff_bdd_of_roots_le (B := R) (d := Fintype.card κ) (Int.castRingHom ℂ)
      T.charpoly_monic (IsAlgClosed.splits _) T.charpoly_natDegree_eq_dim.le (fun z hz => by
        apply h
        rw [Matrix.charpoly_map]
        exact Polynomial.isRoot_of_mem_roots hz) k
    rw [Polynomial.coeff_map, max_eq_left hR] at hb
    have h1 : ((a.natAbs : ℕ) : ℝ) = ‖(Int.castRingHom ℂ) (T.charpoly.coeff k)‖ := by
      simp [w692773, hχ]
    have h2 : ((Fintype.card κ).choose (Fintype.card κ / 2) : ℝ) ≤ 2 ^ Fintype.card κ := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    rw [h1, mul_pow, mul_comm]
    exact hb.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · have := congrArg (aeval T) (mul_comm (X : ℤ[X]) (-(C a.sign * q.divX)))
    rwa [map_mul, map_mul, aeval_X] at this
  · have e : X ^ k * (C ((a.natAbs : ℕ) : ℤ) - X * -(C a.sign * q.divX)) = C a.sign * χ := by
      have e1 : ((a.natAbs : ℕ) : ℤ) = a.sign * a := by rw [Int.sign_mul_self_eq_natAbs]
      have e2 : q = q.divX * X + C a := by rw [← w190203, Polynomial.divX_mul_X_add]
      rw [e1, C_mul]
      conv_rhs => rw [hq, e2]
      ring
    have := congrArg (aeval T) e
    rw [map_mul, map_mul, hχ, Matrix.aeval_self_charpoly, mul_zero, map_sub, map_mul, map_pow, aeval_X,
      aeval_C, Algebra.algebraMap_eq_smul_one] at this
    exact this

end w810138.w107632
