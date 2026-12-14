import Mathlib
set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace w341306.w909238
variable {n : ℕ}

theorem w942729 {F : MvPolynomial (Fin n) ℤ} {D : ℤ} (h : ∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) ℤ) * X i ^ N ∈ Ideal.span (insert F (Set.range fun j => pderiv j F)))
    {A : Type} [CommRing A] (u : IsUnit (D : A)) (k : Type) [Field k] (φ : A →+* k) (x : Fin n → k) (h0 : eval₂ φ x (map (Int.castRingHom A) F) = 0)
    (h1 : ∀ i, eval₂ φ x (pderiv i (map (Int.castRingHom A) F)) = 0) : x = 0 := by
  funext i
  obtain ⟨N, hN⟩ := h i
  simp only [pderiv_map, eval₂_map] at h0 h1
  have := (Ideal.span_le (I := RingHom.ker (eval₂Hom (φ.comp (Int.castRingHom A)) x))).2 (Set.insert_subset h0 (Set.range_subset_iff.2 h1)) hN
  rw [RingHom.mem_ker, map_mul, map_pow, eval₂Hom_X', map_intCast, ← map_intCast φ] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (u.map φ).ne_zero)

theorem low {F : MvPolynomial (Fin n) ℤ} {D : ℤ} {d : ℕ} (hF : F.IsHomogeneous d) (h : ∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) ℤ) * X i ^ N ∈ Ideal.span (insert F (Set.range fun j => pderiv j F)))
    {L : Type} [Field L] (O : ValuationSubring L) (x : Fin n → L) (hx : ∀ i, x i ∈ O) (h1 : ∃ i, O.valuation (x i) = 1) :
    ∃ j, O.valuation (d * D : L) ≤ O.valuation (eval x (pderiv j (map (Int.castRingHom L) F))) := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨N, hN⟩ := h i
  obtain ⟨a, z, hz, e⟩ := Ideal.mem_span_insert.1 hN
  by_contra! c
  simp only [pderiv_map, eval_map] at c
  have m (P : MvPolynomial (Fin n) ℤ) : O.valuation (eval₂Hom (Int.castRingHom L) x P) ≤ 1 := (O.valuation_le_one_iff _).2 (eval₂_mem (fun _ _ => intCast_mem O _) hx)
  have k (P) (hP : P ∈ Ideal.span (Set.range fun j => pderiv j F)) : O.valuation (eval₂Hom (Int.castRingHom L) x P) < O.valuation (d * D : L) := by
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨j, rfl⟩ := hP
      exact c j
    | zero => rw [map_zero, map_zero]; exact zero_le'.trans_lt (c i)
    | add P Q _ _ hP hQ => rw [map_add]; exact O.valuation.map_add_lt hP hQ
    | smul a P _ hP => rw [smul_eq_mul, map_mul, map_mul]; exact (mul_le_of_le_one_left' (m a)).trans_lt hP
  have := k ((d : MvPolynomial (Fin n) ℤ) * ((D : MvPolynomial (Fin n) ℤ) * X i ^ N)) (by
    rw [e, mul_add, mul_left_comm, ← nsmul_eq_mul d F, ← hF.sum_X_mul_pderiv]
    exact add_mem (Ideal.mul_mem_left _ _ (sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))) (Ideal.mul_mem_left _ _ hz))
  rw [map_mul (eval₂Hom _ _), map_mul (eval₂Hom _ _), map_pow, eval₂Hom_X', map_natCast, map_intCast, ← mul_assoc, map_mul O.valuation _ (x i ^ N), map_pow, hi, one_pow, mul_one] at this
  exact lt_irrefl _ this

theorem w502884 (P P' : Matrix (Fin n) (Fin n) ℤ) (s : ℤ) (s0 : s ≠ 0) (h : P' * P = s • 1) (h' : P * P' = s • 1) : ∃ Q : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n), (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) ∧
    ∀ (c : ℝ) (b : Basis (Fin n) ℤ (Fin n → ℤ)), (∀ x j, |(b.repr x j : ℝ)| ≤ c * ‖Q x‖) → ∃ u : GL (Fin n) ℤ, ∀ i j, |((P' * u.val) i j : ℝ)| ≤ c * |(s : ℝ)| := by
  refine ⟨AddMonoidHom.mk' (fun x => WithLp.toLp 2 fun j => ((Matrix.vecMul x P j : ℤ) : ℝ)) fun x y => by ext j; simp [Matrix.add_vecMul], fun x x0 => ?_, fun c b hb => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (show Matrix.vecMul x P ≠ 0 from fun e => x0 (by
      have := congrArg (Matrix.vecMul · P') e
      simp only [Matrix.vecMul_vecMul, h', Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.zero_vecMul] at this
      exact (smul_eq_zero.1 this).resolve_left s0))
    refine le_trans ?_ (PiLp.norm_apply_le _ j)
    exact (show (1 : ℝ) ≤ |((Matrix.vecMul x P j : ℤ) : ℝ)| by exact_mod_cast Int.one_le_abs hj)
  refine ⟨⟨(b.toMatrix (Pi.basisFun ℤ _)).transpose, ((Pi.basisFun ℤ _).toMatrix b).transpose, by rw [← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]⟩, fun i j => ?_⟩
  have e1 : (P' * (b.toMatrix (Pi.basisFun ℤ _)).transpose) i j = b.repr (P' i) j := by
    conv_rhs => rw [← (Pi.basisFun ℤ _).sum_repr (P' i), map_sum, Finset.sum_apply']
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl
  have e2 : (WithLp.toLp 2 fun j => ((Matrix.vecMul (P' i) P j : ℤ) : ℝ)) = EuclideanSpace.single i (s : ℝ) := by
    ext l
    have : Matrix.vecMul (P' i) P l = (P' * P) i l := rfl
    simp [this, h, Matrix.one_apply, eq_comm]
  have := hb (P' i) j
  rwa [← e1, AddMonoidHom.mk'_apply, e2, EuclideanSpace.norm_single] at this

theorem v152324 {g : GL (Fin n) ℚ} {t : ℤ} (t0 : t ≠ 0) (h : ∀ i j, IsIntegral ℤ (t * g.val i j) ∧ IsIntegral ℤ (t * (g⁻¹).val i j)) : ∃ Q : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n), (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) ∧
    ∀ (c : ℝ) (b : Basis (Fin n) ℤ (Fin n → ℤ)), (∀ x j, |(b.repr x j : ℝ)| ≤ c * ‖Q x‖) → ∃ u : GL (Fin n) ℤ, ∀ i j,
      ‖algebraMap ℚ ℂ (((g⁻¹).val * u.val.map (Int.castRingHom ℚ)) i j)‖ ≤ c * |(t : ℝ)| := by
  choose P hP using fun i j => IsIntegrallyClosed.isIntegral_iff.1 (h i j).1
  choose P' hP' using fun i j => IsIntegrallyClosed.isIntegral_iff.1 (h i j).2
  have e : (Int.castRingHom ℚ).mapMatrix (Matrix.of P) = (t : ℚ) • g.val := Matrix.ext hP
  have e' : (Int.castRingHom ℚ).mapMatrix (Matrix.of P') = (t : ℚ) • (g⁻¹).val := Matrix.ext hP'
  have inj : Function.Injective ((Int.castRingHom ℚ).mapMatrix (m := Fin n)) := Matrix.map_injective (RingHom.injective_int _)
  obtain ⟨Q, w087246, w105579⟩ := w502884 (.of P) (.of P') (t * t) (mul_ne_zero t0 t0)
    (inj (by rw [map_mul, e, e', map_zsmul, map_one, smul_mul_smul_comm, Units.inv_mul, ← Int.cast_mul, Int.cast_smul_eq_zsmul]))
    (inj (by rw [map_mul, e, e', map_zsmul, map_one, smul_mul_smul_comm, Units.mul_inv, ← Int.cast_mul, Int.cast_smul_eq_zsmul]))
  refine ⟨Q, w087246, fun c b hb => (w105579 c b hb).imp fun u hu i j => ?_⟩
  have k : (((Matrix.of P' * u.val) i j : ℤ) : ℚ) = t * ((g⁻¹).val * u.val.map (Int.castRingHom ℚ)) i j := by
    have := map_mul (Int.castRingHom ℚ).mapMatrix (.of P') u.val
    rw [e', smul_mul_assoc] at this
    exact congrFun (congrFun this i) j
  have := hu i j
  rw [← Rat.cast_intCast, k, Rat.cast_mul, Rat.cast_intCast, Int.cast_mul, abs_mul, abs_mul, mul_left_comm] at this
  rw [eq_ratCast, Complex.norm_ratCast]
  exact le_of_mul_le_mul_left this (abs_pos.2 (Int.cast_ne_zero.2 t0))

theorem v952775 {c c₂ c₃ w319233 d : ℕ} {N D B : ℝ} (w314287 : 0 ≤ N) (w858269 : 0 ≤ B) (hD : D ≤ c₂ * ((c + 1) * N ^ c) ^ c₂) (hB : B ≤ w319233 * (d * N * D)) :
    c₃ * (c₂ * ((c + 1) * N ^ c) ^ c₂) * B ^ d ≤ (c₃ * (c₂ * (c + 1) ^ c₂) * (w319233 * d * (c₂ * (c + 1) ^ c₂)) ^ d : ℕ) * N ^ (c * c₂ + (1 + c * c₂) * d) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w858269 (hB.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity))) d) (by positivity)).trans_eq ?_
  push_cast
  simp only [mul_pow, pow_add, pow_mul, pow_one]
  ring
end w341306.w909238
