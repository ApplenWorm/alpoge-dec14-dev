module
public import P.M86687

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492

namespace w564701

variable {γ ι S : Type} [CommRing S] [Fintype γ] [Fintype ι]

theorem w377777 (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    D (w021680 c x P) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k * w021680 c x (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [w021680]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k h =>
    have hX : ∀ j, w021680 c x (pderiv j (p * X k)) = w021680 c x (pderiv j p) * Sum.elim c x k +
        if j = k then w021680 c x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hj : j = k
      · subst hj; simp [w021680, add_comm, mul_comm]
      · simp [w021680, Ne.symm hj, hj, add_comm, mul_comm]
    simp only [hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, D.leibniz, h]
    have hk : D (w021680 c x (X k)) = Sum.elim (D ∘ c) (D ∘ x) k := by
      cases k <;> simp [w021680]
    have hk' : w021680 c x (X k) = Sum.elim c x k := by cases k <;> simp [w021680]
    rw [hk, hk', smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [← mul_assoc]
    rw [add_comm]; congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem w417466 (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    D (w930919 c x Θ a) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k *
      w930919 c x Θ (a.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      w930919 c x Θ (Polynomial.derivative a) * D Θ := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    have hs : ∀ k, (p + q).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        p.sum (fun n b => Polynomial.monomial n (pderiv k b)) + q.sum (fun n b => Polynomial.monomial n (pderiv k b)) :=
      fun k => Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n b b' => by simp)
    simp only [w930919, Polynomial.eval₂_add, map_add, hs] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n b =>
    have hs : ∀ k, (Polynomial.monomial n b).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        Polynomial.monomial n (pderiv k b) := fun k => Polynomial.sum_monomial_index _ _ (by simp)
    simp only [w930919, hs, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_natCast,
      D.leibniz, D.leibniz_pow, w377777, smul_eq_mul, nsmul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    · ring


end w564701

theorem w493176 : w564701 := by
  intro γ σ S _ _ _ _ s r 𝒮 D c t ϑ f hW hW'
  have key := w564701.w417466 D c t ϑ 𝒮.W
  rw [hW, D.map_zero] at key
  have hθ : D ϑ = -(∑ k, Sum.elim (D ∘ c) (D ∘ t) k *
      w930919 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
      w930919 c t ϑ (Polynomial.derivative 𝒮.W) := by
    field_simp
    linear_combination -key
  rw [w564701.w417466, hθ]
  simp only [w156643.v739766]
  field_simp
  ring

end w439130.v262029.w988133.v645707
