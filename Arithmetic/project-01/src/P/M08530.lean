import P.M55684

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial w439130.V w439130.V.v817492
open w439130.V.w214750.v126221 (subst)

namespace w570292

theorem w811663 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : w021680 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [w021680, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [w021680, subst] at hp ⊢ <;> rw [hp]

theorem w155648 {F γ ι K S : Type} [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
    (c : γ → F) {T : ι → K} (hT : AlgebraicIndependent F T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : w021680 (algebraMap F K ∘ c) T f = 0) : w021680 (algebraMap F S ∘ c) t f = 0 := by
  rw [w811663] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem w129216 {γ ι R : Type} [CommRing R] (c : γ → R) (t : ι → R) (θ : R)
    (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h0 : w930919 c t θ W = 0) :
    w930919 c t θ P = w930919 c t θ (P %ₘ W) := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div P W]
  simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

theorem w644490 {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, w021680 c t (P.coeff k) = 0) : w930919 c t θ P = 0 := by
  rw [w930919, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

end w570292

open w570292 in
theorem w860281 : w570292 := by
  intro F γ ι K S _ _ _ _ _ c T Θ W P hT hW w159613 w547309 hP t θ hθ
  have hR := w159613 (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW)
    (by rw [← w129216 _ _ _ W P w547309]; exact hP)
  rw [w129216 _ _ _ W P hθ]
  exact w644490 _ _ _ _ fun k => w155648 c hT t (hR k)

end w439130.v262029.v819083.w964330
