import Mathlib

open MvPolynomial

namespace w439130.w705092.w541206.v228379.w041046

private theorem w006819 {σ W B : Type} [CommRing B] (δ : σ → B) (q : MvPolynomial σ ℤ) :
    aeval (C ∘ δ : σ → MvPolynomial W B) q = C (aeval δ q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp]

theorem w764089 {σ W B : Type} [CommRing B] {δ : σ → B}
    (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ →ₐ[ℤ] B)) :
    Function.Surjective (aeval (Sum.elim (C ∘ δ) X) : MvPolynomial (σ ⊕ W) ℤ →ₐ[ℤ] MvPolynomial W B) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨q, rfl⟩ := h b
    refine ⟨rename Sum.inl q, ?_⟩
    rw [aeval_rename, Sum.elim_comp_inl, w006819]
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | mul_X p w hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a * X (Sum.inr w), by rw [map_mul, ha, aeval_X, Sum.elim_inr]⟩

theorem w548810 {σ B : Type} [CommRing B] {δ : σ → B} (m : B)
    (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ →ₐ[ℤ] B)) :
    Function.Surjective (aeval (fun o : Option σ =>
      o.elim (IsLocalization.Away.invSelf (S := Localization.Away m) m) (algebraMap B (Localization.Away m) ∘ δ)) :
      MvPolynomial (Option σ) ℤ →ₐ[ℤ] Localization.Away m) := by
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj m z
  obtain ⟨q, rfl⟩ := h a
  refine ⟨rename some q * X none ^ n, ?_⟩
  have hc : (fun o : Option σ => o.elim (IsLocalization.Away.invSelf (S := Localization.Away m) m)
      (algebraMap B (Localization.Away m) ∘ δ)) ∘ some = algebraMap B (Localization.Away m) ∘ δ := rfl
  have key : ∀ q : MvPolynomial σ ℤ, aeval (algebraMap B (Localization.Away m) ∘ δ) q =
      algebraMap B (Localization.Away m) (aeval δ q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp]
  rw [map_mul, map_pow, aeval_rename, hc, key, aeval_X, ← hz]
  simp only [Option.elim_none]
  rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

theorem w624885 {σ V B : Type} [CommRing B] {δ : σ → B} (γ : V → B) (e : σ → V)
    (he : γ ∘ e = δ) (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ →ₐ[ℤ] B)) :
    Function.Surjective (aeval γ : MvPolynomial V ℤ →ₐ[ℤ] B) := by
  intro b
  obtain ⟨q, rfl⟩ := h b
  exact ⟨rename e q, by rw [aeval_rename, he]⟩

end w439130.w705092.w541206.v228379.w041046
