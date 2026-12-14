import P.M37235
import P.M03497
import P.M35996

noncomputable section
namespace w387988.w430892
open NumberField w403962.v227629 w257916 MvPolynomial w439130.V.w618655
namespace w178517

theorem v063077 (H : MvPolynomial Unit ℤ) (j : ℕ) :
    (uniqueAlgEquiv ℤ Unit H).coeff j = H.coeff (Finsupp.single () j) := by
  induction H using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [uniqueAlgEquiv_monomial, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = Finsupp.single () j
    · subst h
      simp
    · have h' : d default ≠ j := fun h' => h (Finsupp.ext fun u => by cases u; simpa using h')
      simp [h, h']
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, hP, hQ]
    rfl

theorem w078311 {E : Type} [Field E] {g : ℕ} {t : E} (h : w536890 g fun _ : Unit => t) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ 2 ^ g ∧ IsIntegral ℤ (c • t) := by
  obtain ⟨H, w152520, ⟨-, hHs⟩, w757326⟩ := h
  set P := uniqueAlgEquiv ℤ Unit H
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 w152520
  have w462405 : Polynomial.aeval t P = 0 := by
    rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← MvPolynomial.aeval_def]
    exact w757326
  refine ⟨P.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hP0, ?_, isIntegral_leadingCoeff_smul (p := P) (x := t) w462405⟩
  rw [Polynomial.leadingCoeff, v063077]
  refine le_trans ?_ hHs
  by_cases hm : Finsupp.single () P.natDegree ∈ H.support
  · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

end w178517

open w178517 in
theorem w860863 : w178517 := by
  intro G G' w513829 g k E _ _ _ _ _ V hV
  have hG : 2 * 2 ^ g ≤ G' g := by
    have h1 : 2 * 2 ^ g ≤ (g + 2) ^ (g + 2) :=
      calc 2 * 2 ^ g ≤ 2 ^ (g + 2) := by rw [pow_add]; omega
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    exact h1.trans ((w513829.1.2 g).trans ((w513829.1.w464388 g).trans (by simpa using w513829.2 g)))
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have : IsAlgClosure ℚ E := ⟨IsAlgClosure.isAlgClosed k, inferInstance⟩
  let φ : E ≃ₐ[ℚ] w456366 := IsAlgClosure.equiv ℚ E w456366
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ g) (pow_ne_zero _ two_ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  let eA : w456366 →+* PadicAlgCl p := (IsAlgClosed.lift : w456366 →ₐ[ℚ] PadicAlgCl p).toRingHom
  let w038366 := eA.comp (φ : E →+* w456366)
  refine ⟨p, w083128 w038366, hp, g.lt_two_pow_self.trans hlo, hhi.trans hG, ?_, fun t ht => ?_, fun F hF => ⟨?_, ?_⟩⟩
  · rw [v331342, map_natCast]
    exact v106995.w013709.2 dvd_rfl
  · obtain ⟨c, hc0, hcg, hci⟩ := w078311 (hV.2 t ht)
    have := w728768 (hci.map w038366.toIntAlgHom)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, w625013 p hc0 (hcg.trans_lt hlo), one_mul] at this
    exact this
  · have : FiniteDimensional ℚ F := Module.Finite.trans k F
    have : NumberField F := ⟨⟩
    have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    obtain ⟨σ, q, hq, hqp, hσ⟩ := w334269 F w038366
    refine ⟨σ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩,
      q, hq, ?_, w628549 w038366 _ q hσ⟩
    rwa [Module.finrank_mul_finrank ℚ k F]
  · exact w793710 F φ eA

end w387988.w430892
