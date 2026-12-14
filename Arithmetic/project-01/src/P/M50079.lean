import P.M63483

noncomputable section
namespace w439130.v274497.w205963
open MvPolynomial w439130.V
open w439130.V.w214750.v126221 (subst)

variable {k : Type} [CommRing k]

theorem w276559 {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x P = aeval (Sum.elim c x) P := by
  rw [w021680, aeval_def, algebraMap_int_eq]
  rfl

theorem w922060 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem w266774 {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m, aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section w806029
variable {γ ι : Type} [Fintype ι]

def w012267 (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, w021680 c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem w234530 (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    w012267 c x w (P - Q) = w012267 c x w P - w012267 c x w Q := by
  simp [w012267, sub_mul, Finset.sum_sub_distrib]

theorem w897459 : w012267 c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [w012267]

theorem w605689 (g : γ) : w012267 c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [w012267, pderiv_X]

theorem w805932 [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    w012267 c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l, aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, w276559, aeval_rename]
  rfl

theorem w235620 {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    w012267 c x w (aeval Φ P) = ∑ m, aeval (fun n => w021680 c x (Φ n)) (pderiv m P) * w012267 c x w (Φ m) := by
  simp only [w012267, w266774, map_sum, map_mul, w276559, w922060, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end w806029

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem w164211 (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) = w021680 c x P := by
  rw [subst, w276559]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem w021125 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr, smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end w439130.v274497.w205963
