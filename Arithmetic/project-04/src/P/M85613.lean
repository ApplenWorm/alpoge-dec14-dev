module
public import P.M35681
public import P.M95993

@[expose] public section

namespace w387988

open NumberField Matrix
open scoped MatrixGroups Classical

namespace w037496

section Torsion

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]

theorem w136405 (σ σ' : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    w465311 W (σ.trans σ') P = w465311 W σ' (w465311 W σ P) := by
  simp only [w465311]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem w227578 {e₁ : (Fin 2 → ZMod p) →+ w316265 W} (h₁ : w900482 W p e₁)
    (e₂ : (Fin 2 → ZMod p) →+ w316265 W) :
    ∃ C : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ a, e₂ a = e₁ (C *ᵥ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = e₂ a := by
    intro a
    apply h₁.2
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, this, map_zero]
  choose f hf using hmem
  let φ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := h₁.1 (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => h₁.1 (by rw [hf, map_add, map_add, hf, hf]) }
  refine ⟨LinearMap.toMatrix' (φ.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf a).symm

theorem w004879 (t : ZMod p) (a : Fin 2 → ZMod p) (G : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ![a 0, t * a 1] ᵥ* G = (Gᵀ * diagonal ![1, t]) *ᵥ a := by
  rw [← mulVec_mulVec, mulVec_transpose]
  congr 1
  ext i
  fin_cases i <;> simp [mulVec_diagonal]

theorem w724615 (q : ℕ) (hq : q.Prime) (w739633 : 20 ≤ q) : ∃ n s k, w629690 q n s k := by
  have h2 : q % 2 = 1 := by
    by_contra h
    have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : q % 3 ≠ 0 := by
    intro h
    have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold w629690
  have w376869 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with w977972 | w977972 <;> rcases w376869 with w376869 | w376869 | w376869 | w376869
  · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

end Torsion

end w037496

open w037496 w395741 in
theorem w984366 : w037496 := by
  intro w900837 w241762 w577424 hMod F _ _ W p hΔ hp w796932 hd w886819
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s, k, w139591⟩ := w724615 p hp w796932
  obtain ⟨κ, hκ⟩ := w241762 n w139591.1
  obtain ⟨ρ, hρ⟩ := w577424 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, w245098, -⟩ := hMod _ _ hc
  obtain ⟨eg, f₀, ζ, hbg, -, hζ, hact⟩ := w900837 F W p n s k κ ρ ι τ μ hΔ (by omega) w139591 hκ hρ w245098
  have hprim : IsPrimitiveRoot ζ p := by
    refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
    rw [hζ, ← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨e, he, w721173⟩ := w886819
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨C, hC⟩ := w227578 hbg e
  obtain ⟨D, hD⟩ := w227578 he eg
  have hCD : C * D = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    apply hbg.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec, ← hC, ← hD]
  have w213392 : C.det * D.det = 1 := by rw [← det_mul, hCD, det_one]
  set u : ZMod p := (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det with hu
  have hunit : IsUnit u := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hcop : u.val.Coprime p := by
    have := ZMod.val_coe_unit_coprime hunit.unit
    rwa [IsUnit.unit_spec] at this
  obtain ⟨σ₀, w645331⟩ := w691152 p hp hd hprim hcop
  obtain ⟨t, g₀, w773971, hg₀, -⟩ := hact σ₀
  have ht : t = u := by
    rw [w645331] at w773971
    exact ZMod.val_injective p (hprim.pow_inj (ZMod.val_lt u) (ZMod.val_lt t) w773971).symm
  set N := D * (((g₀.1)ᵀ * diagonal ![1, t]) * C) with w902749
  have hN : ∀ v, w465311 W σ₀ (e v) = e (N *ᵥ v) := by
    intro v
    rw [hC, hg₀, w004879, hD, w902749]
    simp only [mulVec_mulVec]
  have w870936 : N.det = u := by
    rw [w902749, det_mul, det_mul, det_mul, det_transpose, g₀.2, det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [ht]
    linear_combination u * w213392
  have w874086 : IsUnit N.det := w870936 ▸ hunit
  let h : SL(2, ZMod p) := ⟨N⁻¹ * g, by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', w870936, ← hu]
    exact inv_mul_cancel₀ hunit.ne_zero⟩
  obtain ⟨σ₁, w249129⟩ := w721173 h
  refine ⟨σ₁.trans σ₀, fun v => ?_⟩
  rw [w136405, w249129, hN, mulVec_mulVec]
  congr 2
  exact mul_nonsing_inv_cancel_left _ _ w874086

end w387988
