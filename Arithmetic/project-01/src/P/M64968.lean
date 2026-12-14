import P.M02337

open MvPolynomial Matrix

namespace w341306.w776185

theorem w771673.ev {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (x : Fin n → B) (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    eval₂ φ x (subst g F) = eval₂ φ (g.map φ *ᵥ x) F :=
  (eval₂Hom_bind₁ φ x _ F).trans (congrArg (eval₂ φ · F) (funext fun i => by simp [mulVec, dotProduct]))

theorem w771673.w107538 {A : Type} [CommRing A] {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) (j : Fin n) :
    pderiv j (subst g F) = ∑ i, g i j • subst g (pderiv i F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have a : pderiv j (∑ l, C (g k l) * X l : MvPolynomial (Fin n) A) = C (g k j) := by simp [pderiv_X, Pi.single_apply]
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, a, map_add, smul_add, Finset.sum_add_distrib, ← mul_smul_comm, ← Finset.mul_sum]
    congr 2
    simp [pderiv_X, Pi.single_apply, apply_ite, smul_eq_C_mul]

theorem w771673.v387518 {A : Type} [CommRing A] {n : ℕ} (g g' : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    subst g (subst g' F) = subst (g' * g) F :=
  (comp_aeval_apply _ _ F).trans (congrArg (aeval · F) (funext fun i => by
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm))

theorem w802013 : w024822 := fun A _ n d g g' F => by
  refine ⟨(congrArg (aeval · F) (funext fun i => ?_)).trans (aeval_X_left_apply F), w771673.v387518 g g' F, fun h => ?_, fun u h k _ φ x a b => ?_, w771673.w107538 g F,
    fun x => w771673.ev (RingHom.id A) x g F, fun B _ φ => (map_bind₁ φ _ F).trans (congrArg (aeval · (map φ F)) (funext fun i => by simp))⟩
  · simp [one_apply, apply_ite C]
  · unfold subst
    simpa only [one_mul] using h.aeval _ fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X (g i j) j
  · have n : (g.map φ).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (u.map φ.mapMatrix)).ne_zero
    refine eq_zero_of_mulVec_eq_zero n (h k φ _ ((w771673.ev φ x g F).symm.trans a) (congrFun (eq_zero_of_vecMul_eq_zero n
      (v := fun i => eval₂ φ (g.map φ *ᵥ x) (pderiv i F)) (funext fun j => ?_))))
    have := b j
    rw [w771673.w107538, eval₂_sum] at this
    simp only [smul_eq_C_mul, eval₂_mul, eval₂_C, w771673.ev] at this
    simpa only [vecMul, dotProduct, map_apply, Pi.zero_apply, mul_comm] using this

end w341306.w776185
