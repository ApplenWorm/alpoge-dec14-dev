import Mathlib
set_option autoImplicit false

namespace w249175.P.v261831
open MvPolynomial

theorem v952775 {a y d : ℕ} (h2 : 2 ≤ a) (h : (a ^ a ^ a ^ a ^ a).factorial ≤ y) (d0 : 0 < d) : (a * d) ^ a ≤ (2 * d) ^ y := by
  have a0 : 0 < a := by omega
  have h1 : a * d ≤ (2 * d) ^ a := by
    rw [mul_pow]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.le_self_pow a0.ne' d)
  refine (Nat.pow_le_pow_left h1 a).trans ?_
  rw [← pow_mul, ← pow_two]
  exact Nat.pow_le_pow_right (by omega) (((Nat.pow_le_pow_right a0 (h2.trans (Nat.le_self_pow (Nat.pow_pos a0).ne' a))).trans
    (Nat.self_le_factorial _)).trans h)

theorem w755921 {g R : ℕ} (h : ((4 ^ g : ℕ) : ℕ∞) ≤ (2 ^ R : ℕ)) : g ≤ R :=
  (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left (by omega) g).trans (Nat.cast_le.1 h))

theorem v489398 {K ι : Type} [Field K] [Fintype ι] {β : ℕ} (p : (Fin β → ι) → K) : ∃ P : MvPolynomial ι K, ∀ (c : K) (y : ι → K),
    eval (c • y) P = c ^ β * (p ⬝ᵥ fun w => ∏ s, y (w s)) :=
  ⟨∑ w, C (p w) * ∏ s, X (w s), fun c y => by simp [dotProduct, Finset.mul_sum, Finset.prod_mul_distrib, mul_left_comm]⟩

theorem v037707 {I J A : Type} (σ : I ≃ J) {f g : I → A} (h : f ∘ σ.symm = g ∘ σ.symm) : f = g := σ.symm.surjective.injective_comp_right h

theorem val {I J K : Type} [Field K] (e : K →+* ℂ) (σ : I ≃ J) {f : I → ℂ} {y : I → K} {x : J → K} {κ : ℂ} {c : K} (h : f = κ • (e ∘ y))
    (p : y = c • (x ∘ σ)) : f ∘ σ.symm = (κ * e c) • (e ∘ x) := by
  funext j
  simp [h, p, mul_assoc]

theorem all {I J K : Type} [Field K] (e : K →+* ℂ) (σ : I ≃ J) {f : I → ℂ} {η : J → K} {κ : ℂ} (h : f ∘ σ.symm = κ • (e ∘ η)) :
    f = κ • (e ∘ (η ∘ σ)) := by
  funext i
  simpa using congrFun h (σ i)

theorem v655071 {G T : Type} [AddCommGroup G] [AddCommGroup T] (f : G →+ T) (hf : Function.Injective f) {p : T → Prop} (h : ∀ a, p a → ∃ P, f P = a) :
    {a | p a ∧ IsOfFinAddOrder a}.encard ≤ {P : G | ∃ n : ℕ, 0 < n ∧ n • P = 0}.encard := by
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le f _)
  rintro a ⟨h1, h2⟩
  obtain ⟨P, rfl⟩ := h a h1
  exact ⟨P, isOfFinAddOrder_iff_nsmul_eq_zero.1 (hf.isOfFinAddOrder_iff.1 h2), rfl⟩

end w249175.P.v261831
