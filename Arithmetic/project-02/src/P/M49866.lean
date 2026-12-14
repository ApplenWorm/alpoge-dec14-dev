import P.M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w464814

open w439130.w705092.w151119

variable {R : Type} [CommRing R]

private lemma w142036 {x : R⸨X⸩} (hx : ∀ n < 0, x.coeff n = 0) :
    ∃ p : PowerSeries R, HahnSeries.ofPowerSeries ℤ R p = x := by
  refine ⟨PowerSeries.mk fun n => x.coeff n, ?_⟩
  ext i
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · exact (hx i h).symm
  · rw [PowerSeries.coeff_mk]
    congr 1
    omega

private lemma w442733 (Q : MvPolynomial (Fin 3) R) :
    Polynomial.derivative (aeval (![0, 1, Polynomial.X] : Fin 3 → Polynomial R) Q) =
      aeval (![0, 1, Polynomial.X] : Fin 3 → Polynomial R) (pderiv 2 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, Derivation.leibniz, pderiv_X, smul_eq_mul]
    fin_cases i <;> simp
    ring

theorem w938263 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) {M : ℕ}
    (hM : 1 ≤ M) :
    ∃ e ∈ (aeval (R := R) X).range, (∃ u ∈ (aeval (R := R) X).range, 1 - e = X 2 ^ M * u) ∧
      (∃ w ∈ (aeval (R := R) X).range, X 2 ^ M * e = X 0 ^ M * w) ∧
      ∃ t ∈ (aeval (R := R) X).range, e * X 2 = X 0 * t := by
  obtain ⟨-, -, -, w966046, hX1, ρ, hGX, w639332, hρ, -, w168253⟩ := hP
  have hP' : ∀ i, ∃ p : PowerSeries R, HahnSeries.ofPowerSeries ℤ R p = X i :=
    fun i => w142036 (w639332 i).2
  choose P hP using hP'
  obtain ⟨w022882, w026508⟩ := w142036 hρ
  let ι : PowerSeries R →ₐ[R] R⸨X⸩ :=
    { HahnSeries.ofPowerSeries ℤ R with
      commutes' := fun _ => rfl }
  have hι : ∀ p, ι p = HahnSeries.ofPowerSeries ℤ R p := fun p => rfl
  have w034320 : ∀ Q : MvPolynomial (Fin 3) R, ι (aeval P Q) = aeval X Q := by
    intro Q
    rw [comp_aeval_apply]
    simp only [hι, hP]
  have hκ : ∀ Q : MvPolynomial (Fin 3) R,
      PowerSeries.constantCoeff (aeval P Q) = eval ![0, 1, 0] Q := by
    intro Q
    rw [map_aeval]
    have h1 : (PowerSeries.constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
      ext r; simp
    have h2 : (fun i => PowerSeries.constantCoeff (P i)) = ![0, 1, 0] := by
      funext i
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← (w639332 i).1, ← hP i,
        ← LaurentSeries.coeff_coe_powerSeries]
      rfl
    rw [h1, h2]
    rfl
  have w736210 : eval ![0, 1, 0] G = 0 := by
    rw [← hκ]
    have : aeval P G = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [← hι, w034320, hGX, map_zero]
    rw [this, map_zero]
  have hunit : IsUnit (eval ![0, 1, 0] (pderiv 2 G)) := by
    rw [← hκ]
    have h3 := congrFun w168253 2
    simp only [cross_apply, w966046, hX1, LaurentSeries.derivative_apply, Pi.smul_apply, smul_eq_mul, w466165,
      Matrix.cons_val] at h3
    have w110546 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
      rw [← HahnSeries.single_zero_one (Γ := ℤ) (R := R), LaurentSeries.hasseDeriv_single]; simp
    have hds : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
      rw [LaurentSeries.hasseDeriv_single]; simp
    rw [w110546, hds] at h3
    have h4 : w022882 * aeval P (pderiv 2 G) = -1 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [map_mul, ← hι (aeval P _), w034320, w026508, map_neg, map_one]
      simpa using h3.symm
    refine (isUnit_iff_exists_inv.mpr ⟨-w022882, ?_⟩).map _
    rw [mul_neg, mul_comm, h4, neg_neg]
  set v : Fin 3 → Polynomial R := ![0, 1, Polynomial.X] with w573381
  set p := aeval v G with hp
  have w215382 : ∀ Q : MvPolynomial (Fin 3) R, (aeval v Q).eval 0 = eval ![0, 1, 0] Q := by
    intro Q
    have w990265 : (fun i => Polynomial.aeval (0 : R) (v i)) = ![0, 1, 0] := by
      funext i
      fin_cases i <;> simp [v]
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, w990265]
    rfl
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, w215382, w736210]
  have hp1 : IsUnit (p.coeff 1) := by
    have : p.coeff 1 = (Polynomial.derivative p).coeff 0 := by
      rw [Polynomial.coeff_derivative]; simp
    rw [this, Polynomial.coeff_zero_eq_eval_zero, hp, w442733, w215382]
    exact hunit
  set p₁ := Polynomial.divX p with hp₁
  have hpp : p = p₁ * Polynomial.X := by
    have := Polynomial.divX_mul_X_add p
    rw [hp0, map_zero, add_zero] at this
    exact this.symm
  obtain ⟨c, hc⟩ := hp1
  have hcop : IsCoprime (Polynomial.X : Polynomial R) p₁ := by
    have hq := Polynomial.divX_mul_X_add p₁
    rw [hp₁, Polynomial.coeff_divX, zero_add, ← hc] at hq
    refine ⟨-(Polynomial.C (↑c⁻¹ : R) * Polynomial.divX p₁), Polynomial.C (↑c⁻¹ : R), ?_⟩
    rw [← hp₁] at hq
    have w491196 : Polynomial.C (↑c⁻¹ : R) * Polynomial.C (↑c : R) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    linear_combination (-(Polynomial.C (↑c⁻¹ : R))) * hq + w491196
  obtain ⟨A, B, hAB⟩ := hcop.pow (m := M) (n := M)
  set v' : Fin 3 → w042895 R := ![0, MvPolynomial.X 1, MvPolynomial.X 2] with hv'
  obtain ⟨g, hg⟩ : (MvPolynomial.X 0 : w042895 R) ∣ G - aeval v' G := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    conv_lhs => rw [← aeval_X_left_apply G]
    rw [← Ideal.Quotient.mkₐ_eq_mk R, comp_aeval_apply, comp_aeval_apply]
    have w990265 : (fun i => Ideal.Quotient.mkₐ R (Ideal.span {(MvPolynomial.X 0 : w042895 R)})
        (MvPolynomial.X i)) = fun i => Ideal.Quotient.mkₐ R (Ideal.span {(MvPolynomial.X 0 : w042895 R)}) (v' i) := by
      funext i
      fin_cases i
      · rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
        simp [v']
      · rfl
      · rfl
    rw [w990265]
  let ψ : Polynomial R →ₐ[R] R⸨X⸩ := (aeval X).comp (Polynomial.aeval (MvPolynomial.X 2))
  have w179710 : ∀ q, ψ q ∈ (aeval (R := R) X).range := fun q => AlgHom.mem_range_self _ _
  have w727592 : ψ Polynomial.X = X 2 := by
    show aeval X (Polynomial.aeval (MvPolynomial.X 2) Polynomial.X) = X 2
    rw [Polynomial.aeval_X, aeval_X]
  have w000421 : ψ p = -(X 0 * aeval X g) := by
    have h5 : ψ p = aeval X (aeval v' G) := by
      have hf1 : (fun i => ψ (v i)) = ![0, 1, X 2] := by
        funext i
        fin_cases i
        · exact map_zero ψ
        · exact map_one ψ
        · exact w727592
      have hf2 : (fun i => aeval X (v' i)) = ![0, 1, X 2] := by
        funext i
        fin_cases i
        · exact map_zero _
        · exact (aeval_X X 1).trans hX1
        · exact aeval_X X 2
      rw [hp, comp_aeval_apply, comp_aeval_apply, hf1, hf2]
    have w911673 := congrArg (aeval X) hg
    rw [map_sub, hGX, map_mul, aeval_X] at w911673
    rw [h5]
    linear_combination -w911673
  have hgmem : aeval X g ∈ (aeval (R := R) X).range := AlgHom.mem_range_self _ _
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  refine ⟨ψ (B * p₁ ^ (m + 1)), w179710 _, ⟨ψ A, w179710 _, ?_⟩, ⟨ψ B * (-aeval X g) ^ (m + 1),
    Subalgebra.mul_mem _ (w179710 _) (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ hgmem) _), ?_⟩,
    ⟨-(ψ (B * p₁ ^ m) * aeval X g), Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (w179710 _) hgmem), ?_⟩⟩
  · have := congrArg ψ hAB
    rw [map_add, map_mul, map_mul, map_pow, w727592, map_one] at this
    rw [← this, map_mul]
    ring
  · have : X 2 ^ (m + 1) * ψ (B * p₁ ^ (m + 1)) = ψ B * ψ p ^ (m + 1) := by
      simp only [hpp, map_mul, map_pow, w727592]; ring
    rw [this, w000421]
    ring
  · have : ψ (B * p₁ ^ (m + 1)) * X 2 = ψ (B * p₁ ^ m) * ψ p := by
      simp only [hpp, map_mul, map_pow, w727592]; ring
    rw [this, w000421]
    ring

end w439130.w705092.w151119.w438592.v100749.w464814
