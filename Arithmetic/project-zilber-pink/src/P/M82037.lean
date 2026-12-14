import P.M03544
import P.M73492

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.w172655
open Matrix MvPolynomial

variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : w580425 A N}
theorem v113546 {σ : Type} [Fintype σ] (d : Derivation ℂ A A) (ψ : σ → A) (F : MvPolynomial σ ℂ) :
    d (aeval ψ F) = ∑ i, aeval ψ (pderiv i F) * d (ψ i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp => simp [hp, pderiv_X, Pi.single_apply, apply_ite (aeval ψ), add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem w506126 {ψ : Fin (N + 1) → A} (h : IsUnit (R.w874362 ψ).det) (e : ℕ) :
    ∀ F : MvPolynomial (Fin (N + 1)) ℂ, F.IsHomogeneous e → R.Flat e (aeval ψ F) → F = 0 := by
  induction e with
  | zero =>
    intro F h1 h2
    have := h2 [] le_rfl
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h1.totalDegree_le)] at this ⊢
    simpa [w580425.w324956] using this
  | succ e ih =>
    intro F h1 h2
    have w012213 := h1.sum_X_mul_pderiv
    have h3 : ∀ j, R.Flat e (((fun i => aeval ψ (pderiv i F)) ᵥ* R.w874362 ψ) j) := Fin.cases (by
      have := congrArg (aeval ψ) w012213
      simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul', mul_comm (ψ _)] at this
      exact fun w hw => (congrArg (R.w324956 w) this).trans (w126605 h2 _ w (hw.trans e.le_succ))) fun p w hw =>
        (congrArg (R.w324956 w) (v113546 (R.d p) ψ F)).symm.trans (h2 (p :: w) (Nat.succ_le_succ hw))
    have h4 : ∀ i, pderiv i F = 0 := fun i => ih _ h1.pderiv fun w hw => by
      have := congrFun (vecMul_vecMul (fun i => aeval ψ (pderiv i F)) (R.w874362 ψ) (R.w874362 ψ)⁻¹) i
      rw [mul_nonsing_inv _ h, vecMul_one] at this
      exact (congrArg (R.w324956 w) this).symm.trans ((w682978 w Finset.univ _).trans
        (Finset.sum_eq_zero fun j _ => w126605 (h3 j) ((R.w874362 ψ)⁻¹ j i) w hw))
    simp only [h4, mul_zero, Finset.sum_const_zero] at w012213
    exact (smul_eq_zero.1 w012213.symm).resolve_left e.succ_ne_zero
theorem hom {σ : Type} (ψ : σ → A) {e : ℕ} {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous e) :
    aeval (fun i => Polynomial.C (ψ i) * Polynomial.X) F = Polynomial.C (aeval ψ F) * Polynomial.X ^ e := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν hν => by simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support hν, map_mul, map_prod, map_pow, mul_assoc, Polynomial.algebraMap_apply]
theorem w024069 : w846463 := by
  intro A _ _ N R _ h1 κ _ φ I h2 h3
  let j : MvPolynomial (Fin (N + 1)) ℂ →ₐ[ℂ] Polynomial A := aeval fun i => Polynomial.C ((φ ∘ I) i) * Polynomial.X
  letI := j.toRingHom.toAlgebra
  have key : ∀ (r : MvPolynomial (Fin (N + 1)) ℂ) y, R.Flat r.totalDegree y → Polynomial.C y ∣ j r → r = 0 := fun r y hy h => by
    rw [← sum_homogeneousComponent r] at h ⊢
    refine Finset.sum_eq_zero fun i hi => w506126 (h1 _ h2) i _ (homogeneousComponent_isHomogeneous i r) ?_
    obtain ⟨z, hz⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).1 h i
    simp only [j, map_sum, hom _ (homogeneousComponent_isHomogeneous _ r), Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, if_pos hi] at hz
    exact hz ▸ w126605 (fun w hw => hy w (hw.trans (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))) z
  have al : ∀ a, IsAlgebraic (MvPolynomial (Fin (N + 1)) ℂ) (Polynomial.C (φ a) * Polynomial.X) := fun a => by
    obtain ⟨e, P, P0, w047994, w260135⟩ := h3 a
    refine ⟨optionEquivLeft ℂ _ P, (map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 P0, ?_⟩
    have := hom (fun o : Option _ => φ (o.elim a I)) w047994
    rw [w260135, map_zero, zero_mul] at this
    exact (DFunLike.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom j.toRingHom _).comp (optionEquivLeft ℂ _).toRingEquiv.toRingHom)
      (g := (aeval _).toRingHom) (fun c => by simp [j]) fun o => by cases o <;> simp [j]) P).trans this
  refine (H.w047103.w733495 j.commutes (fun r e => key r 0 (fun w _ => (w884831 R w).map_zero) (Dvd.intro 0 ((mul_zero _).trans e.symm)))
    al).imp fun c hc e P w047994 w260135 => by_contra fun w253539 => ?_
  have := hc P
  rw [hom φ w047994] at this
  obtain ⟨r, w575353, r1, r2⟩ := this (mul_ne_zero (Polynomial.C_ne_zero.2 w253539) (pow_ne_zero _ Polynomial.X_ne_zero))
  exact w575353 (key r _ (fun w hw => w260135 w (hw.trans (r1.trans (Nat.mul_le_mul_left c w047994.totalDegree_le)))) (dvd_of_mul_right_dvd r2))

end w581521.w624951.w172655
