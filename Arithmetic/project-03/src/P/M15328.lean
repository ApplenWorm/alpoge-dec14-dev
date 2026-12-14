module
public import P.M87471

namespace w439130.w611278.w960669.w939290
open MvPolynomial w439130.V.w618655 Finset

public theorem w988770 : w250572 := by
  classical
  intro ι J K F _ _ _ w x a b h hw hx f hf
  have key : ∃ (n : ℕ) (P : MvPolynomial ι ℤ), ∀ (S : Type) [Field S] (z : ι → S), (∀ j, aeval z (b j) ≠ 0) →
      aeval z P = aeval z (∏ j, b j) ^ n * aeval (Sum.elim z fun j => aeval z (a j) / aeval z (b j)) f := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C r => exact ⟨0, C r, fun S _ z _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨⟨n, P, hP⟩, m, Q, hQ⟩ := And.intro hp hq
      refine ⟨n + m, (∏ j, b j) ^ m * P + (∏ j, b j) ^ n * Q, fun S _ z hz => ?_⟩
      simp only [map_add, map_mul, map_pow, hP S z hz, hQ S z hz]
      ring
    | mul_X p i hp =>
      obtain ⟨n, P, hP⟩ := hp
      cases i with
      | inl i => exact ⟨n, P * X i, fun S _ z hz => by simp only [map_mul, hP S z hz, aeval_X, Sum.elim_inl, mul_assoc]⟩
      | inr j =>
        refine ⟨n + 1, P * (a j * ∏ i ∈ univ.erase j, b i), fun S _ z hz => ?_⟩
        have := hz j
        simp only [map_mul, hP S z hz, aeval_X, Sum.elim_inr, pow_succ, ← mul_prod_erase univ b (mem_univ j)]
        field_simp
  obtain ⟨n, P, hP⟩ := key
  have := h P (by rw [hP K w hw, hf, mul_zero])
  rw [hP F x hx, map_prod] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (prod_ne_zero_iff.2 fun j _ => hx j))

end w439130.w611278.w960669.w939290
