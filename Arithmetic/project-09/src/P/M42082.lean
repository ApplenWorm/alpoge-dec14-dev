import P.M11832
import P.M26899

noncomputable section

namespace w439130.w824234.w213464

open MvPolynomial V.w052580

theorem w677218 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Subsingleton (R →+* B)] (k : A →+* B) (v : σ → A)
    (p : MvPolynomial σ R) : k (aeval v p) = aeval (k ∘ v) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (k.comp (algebraMap R A)) (algebraMap R B)]

@[simp] theorem v176007 {R : Type} (a : R) (v : ℕ → R) : v189870 a v 0 = a := rfl

@[simp] theorem v260245 {R : Type} (a : R) (v : ℕ → R) (l : ℕ) : v189870 a v (l + 1) = v l := rfl

theorem v715171 {R S : Type} (k : R → S) (a : R) (v : ℕ → R) :
    k ∘ v189870 a v = v189870 (k a) (k ∘ v) := by
  funext l
  cases l <;> rfl

theorem w462421 {R S : Type} [Zero R] [Zero S] (k : R → S) (hk : k 0 = 0) (T : List ℕ)
    (v : ℕ → R) : k ∘ v918387 T v = v918387 T (k ∘ v) := by
  funext l
  simp only [Function.comp_apply, v918387, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[l]? <;> simp [hk]

theorem w915793 {R : Type} [CommRing R] [i₁ : Algebra ℤ R] [i₂ : Algebra ℤ (Polynomial R)]
    (a : R) (v : ℕ → R) (p : MvPolynomial ℕ ℤ) :
    (aeval (v189870 Polynomial.X fun l => Polynomial.C (v l)) p).eval a = aeval (v189870 a v) p := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  rw [← Polynomial.coe_evalRingHom, w677218, v715171]
  have : (Polynomial.eval a ∘ fun l => Polynomial.C (v l)) = v := by
    funext l
    simp
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, this]

theorem w677677 {R : Type} [CommRing R] [i₂ : Algebra ℤ (Polynomial R)] (v : ℕ → R)
    (p : MvPolynomial ℕ ℤ) :
    Polynomial.derivative (aeval (v189870 Polynomial.X fun l => Polynomial.C (v l)) p) =
      aeval (v189870 Polynomial.X fun l => Polynomial.C (v l)) (pderiv 0 p) := by
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    cases j with
    | zero => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring
    | succ k => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring

theorem v994837 (hC : w173926) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : v107705) :
    p.val x = aeval x (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem w572598 (hC : w173926) (p : v107705) (l : ℕ) :
    v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (p.v187407 l) = pderiv l (v107705.val X p) :=
  (hC p p).2.2.2.1 l

theorem w761917 {R : Type} [CommRing R] [i₁ : Algebra ℤ R] (z : ℕ → R) (i : ℕ)
    (T : List ℕ) (p : MvPolynomial ℕ ℤ) :
    aeval (v189870 (z i) (v918387 T z)) p = aeval z (bind₁ (v189870 (X i) (v918387 T X)) p) := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  rw [aeval_bind₁]
  have h : (fun l => aeval z (v189870 (X i) (v918387 T (X : ℕ → MvPolynomial ℕ ℤ)) l)) =
      v189870 (z i) (v918387 T z) := by
    funext l
    cases l with
    | zero => simp
    | succ l =>
      have := congrFun (w462421 (aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) (map_zero _) T X) l
      simp only [Function.comp_apply] at this
      have hz : (⇑(aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) ∘ X) = z := by
        funext j
        simp
      rw [v260245, v260245, this, hz]
  rw [h]

theorem w203000 {n : ℕ} (g : MvPolynomial (Fin n) ℚ) :
    aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = map (algebraMap ℚ ℂ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem w185930 {n : ℕ} (y : Fin n → ℂ) :
    AlgebraicIndependent ℚ fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l :
      MvPowerSeries (Fin n) ℂ) := by
  rw [algebraicIndependent_iff]
  intro g hg
  let t' : Fin n → MvPolynomial (Fin n) ℂ := fun l => MvPolynomial.C (y l) + X l
  let s : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (aeval fun l => X l - MvPolynomial.C (y l)).toRingHom
  have h₁ : ((↑) : MvPolynomial (Fin n) ℂ → MvPowerSeries (Fin n) ℂ) (aeval t' g) = 0 := by
    have h : (⇑MvPolynomial.coeToMvPowerSeries.ringHom ∘ t') =
        fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l : MvPowerSeries (Fin n) ℂ) := by
      funext l
      simp [t']
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, w677218, h, hg]
  have h₂ : aeval t' g = 0 := MvPolynomial.coe_injective (Fin n) ℂ
    (by rw [h₁, MvPolynomial.coe_zero])
  have h₃ : aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = 0 := by
    have := congrArg s h₂
    have h : (⇑s ∘ t') = X := by
      funext l
      simp [s, t']
    rwa [w677218, map_zero, h] at this
  rw [w203000] at h₃
  exact map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h₃)

end w439130.w824234.w213464
