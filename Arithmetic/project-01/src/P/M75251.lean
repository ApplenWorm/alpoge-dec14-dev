import P.M60607
import P.M86570
import P.M48846
import P.M31320

namespace w595962.v240081

namespace w991502

open w242173.K NumberField Height Module IntermediateField

variable {L : Type} [Field L] [NumberField L]

theorem w626536 : ex (1 / 64) ^ 64 = -1 := by
  rw [ex, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem w148523 : IsIntegral ℚ (ex (1 / 64)) :=
  ⟨Polynomial.X ^ 64 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, w626536,
      neg_add_cancel]⟩

theorem w109507 : finrank ℚ ℚ⟮ex (1 / 64)⟯ ≤ 64 := by
  rw [IntermediateField.adjoin.finrank w148523]
  have h := minpoly.min ℚ (ex (1 / 64)) (Polynomial.monic_X_pow_add_C (1 : ℚ) (n := 64) (by norm_num))
    (by rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, w626536, neg_add_cancel])
  rw [Polynomial.degree_X_pow_add_C (by norm_num)] at h
  exact Polynomial.natDegree_le_of_degree_le h

theorem w621578 (i : L →+* ℂ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
    (f : L →+* K) (ζ : K), (∀ a, j (f a) = i a) ∧ j ζ = ex (1 / 64) ∧ finrank ℚ K ≤ 64 * finrank ℚ L := by
  let R := i.toRatAlgHom.fieldRange
  have w316332 : L ≃ₗ[ℚ] R := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv
  have := w316332.finiteDimensional
  have := IntermediateField.adjoin.finiteDimensional w148523
  let E := R ⊔ ℚ⟮ex (1 / 64)⟯
  have w864189 : finrank ℚ E ≤ 64 * finrank ℚ L := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [← w316332.finrank_eq, mul_comm]
    exact Nat.mul_le_mul_right _ w109507
  refine ⟨E, inferInstance, .of_module_finite ℚ _, E.val.toRingHom,
    i.codRestrict E fun a => (le_sup_left : R ≤ E) ⟨a, rfl⟩,
    ⟨ex (1 / 64), (le_sup_right : ℚ⟮ex (1 / 64)⟯ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ _)⟩,
    fun _ => rfl, rfl, w864189⟩

theorem w337910 {K F ι : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Fintype ι]
    (e : K ≃ₐ[ℚ] F) (y : ι → K) : logHeight (fun c => e (y c)) = logHeight y := by
  have k := w823596.w384056.w276655 e.toRingEquiv.toRingHom y
  rw [← e.toLinearEquiv.finrank_eq] at k
  have : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  exact (div_left_inj' this).1 k

theorem w555419 {K ι : Type} [Field K] [NumberField K] [Fintype ι] (f : L →+* K) (y : ι → L)
    (hK : finrank ℚ K ≤ 64 * finrank ℚ L) : logHeight (fun c => f (y c)) ≤ 64 * logHeight y := by
  have k := w823596.w384056.w276655 f y
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h₀ : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
  rw [div_eq_div_iff d₁.ne' d₀.ne'] at k
  have hK' : (finrank ℚ K : ℝ) ≤ 64 * finrank ℚ L := by exact_mod_cast hK
  refine le_of_mul_le_mul_right ?_ d₀
  rw [k]
  have := mul_le_mul_of_nonneg_right hK' h₀
  linarith

end w991502

open w991502 Module Height

theorem w410853 : w991502 := by
  intro g Ω L _ _ i y hy
  obtain ⟨K, _, _, j, f, ζ, hf, hζ, hK⟩ := w621578 i
  obtain ⟨κ, w568087, e⟩ := hy
  let z : w644027 g 8 K := ⟨Ω.1, j, fun c => f (y c), Ω.2, ⟨ζ, by rw [hζ]; norm_num⟩,
    ⟨κ, w568087, by rw [e]; ext c; simp [hf]⟩⟩
  obtain ⟨y', κ', e', hy'⟩ := z.w134605 (by norm_num) dvd_rfl
  let φ : K →ₐ[ℚ] w630365.v864631 := IsAlgClosed.lift
  let F : w630365.w186652 := φ.fieldRange
  let w772004 : K ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField φ
  have := w772004.toLinearEquiv.finiteDimensional
  have : NumberField F := { }
  refine ⟨F, this, j.comp w772004.symm.toRingEquiv.toRingHom, fun c => w772004 (y' c), κ', ?_, ?_, ?_⟩
  · change w595962.w252331 Ω.1 = _
    rw [e']
    ext c
    simp [z]
  · rw [← w772004.toLinearEquiv.finrank_eq]
    omega
  · rw [w337910]
    refine hy'.trans ((w555419 f y hK).trans ?_)
    have : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
    linarith

end w595962.v240081
