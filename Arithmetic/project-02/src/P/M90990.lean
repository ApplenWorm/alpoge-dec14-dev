import P.M83199

noncomputable section

open MvPolynomial

namespace w439130.w705092.w151119.w579987

variable {A : Type*} [CommRing A]

def w130215 (i : Fin 3) (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ : Fin 3 → A) : MvPolynomial (Fin 3) A :=
  C (eval ξ G) * X i ^ δ + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    C (eval ξ (pderiv j G)) * (X i ^ (δ - 1) * (X j - C (ξ j) * X i))

theorem w601051 (j k : Fin 3) (p : MvPolynomial (Fin 3) A) :
    pderiv j (pderiv k p) = pderiv k (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    have hs : ∀ a b : Fin 3, pderiv a (pderiv b (X l : MvPolynomial (Fin 3) A)) = 0 := by
      intro a b
      rw [pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [pderiv_mul, map_add, hp, hs, mul_zero, add_zero]
    ring

theorem w258360 {i k : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ : Fin 3 → A) (hk : k ≠ i) :
    pderiv k (w130215 i δ G ξ) = C (eval ξ (pderiv k G)) * X i ^ (δ - 1) := by
  have hX : pderiv k (X i : MvPolynomial (Fin 3) A) = 0 := pderiv_X_of_ne (Ne.symm hk)
  have w220495 : ∀ j, pderiv k (C (eval ξ (pderiv j G)) * (X i ^ (δ - 1) * (X j - C (ξ j) * X i))) =
      if j = k then C (eval ξ (pderiv k G)) * X i ^ (δ - 1) else 0 := by
    intro j
    simp only [pderiv_mul, pderiv_pow, hX, map_sub, mul_zero, zero_mul, zero_add]
    rw [pderiv_X, Pi.single_apply]
    split_ifs with h1
    · subst h1; simp
    · simp
  simp only [w130215, map_add, map_sum, w220495, pderiv_C_mul, pderiv_pow, hX, mul_zero, zero_add]
  rw [Finset.sum_ite_eq']
  simp [hk]

theorem w907852 (i : Fin 3) {δ : ℕ} (G : MvPolynomial (Fin 3) A) (ξ : Fin 3 → A) (hδ : 1 ≤ δ) :
    (w130215 i δ G ξ).IsHomogeneous δ := by
  have w745081 : ∀ j, (X j - C (ξ j) * X i : MvPolynomial (Fin 3) A).IsHomogeneous 1 := by
    intro j
    refine (isHomogeneous_X A j).sub ?_
    simpa using (isHomogeneous_C (Fin 3) (ξ j)).mul (isHomogeneous_X A i)
  refine IsHomogeneous.add ?_ (IsHomogeneous.sum _ _ _ fun j _ => ?_)
  · simpa using (isHomogeneous_C (Fin 3) (eval ξ G)).mul ((isHomogeneous_X A i).pow δ)
  · have h := (isHomogeneous_C (Fin 3) (eval ξ (pderiv j G))).mul
      (((isHomogeneous_X A i).pow (δ - 1)).mul (w745081 j))
    convert h using 1
    omega

theorem w874587 (i : Fin 3) (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ y : Fin 3 → A) :
    eval y (w130215 i δ G ξ) = eval ξ G * y i ^ δ + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      eval ξ (pderiv j G) * (y i ^ (δ - 1) * (y j - ξ j * y i)) := by
  simp [w130215]

theorem w022415 {i k : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ y : Fin 3 → A) (hk : k ≠ i) :
    eval y (pderiv k (w130215 i δ G ξ)) = eval ξ (pderiv k G) * y i ^ (δ - 1) := by
  simp [w258360 δ G ξ hk]

theorem w580540 {i j k : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ : Fin 3 → A)
    (hj : j ≠ i) (hk : k ≠ i) : pderiv j (pderiv k (w130215 i δ G ξ)) = 0 := by
  rw [w258360 δ G ξ hk, pderiv_C_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hj)]
  simp

theorem w776765 {i : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) {ξ : Fin 3 → A} (hξ : ξ i = 1) :
    eval ξ (G - w130215 i δ G ξ) = 0 := by
  simp [w874587, hξ]

theorem w551895 {i k : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) {ξ : Fin 3 → A}
    (hξ : ξ i = 1) (hk : k ≠ i) : eval ξ (pderiv k (G - w130215 i δ G ξ)) = 0 := by
  simp [w022415 δ G ξ ξ hk, hξ]

end w439130.w705092.w151119.w579987
