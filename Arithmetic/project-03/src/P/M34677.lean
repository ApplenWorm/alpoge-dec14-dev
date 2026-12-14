module
public import P.M76093

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973)

structure v754175 (ι κ : Type) [Fintype ι] [Fintype κ] (c N : ℕ) where
  ρ : κ → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  η : ι → MvPolynomial (ι ⊕ Option κ) ℤ
  w502997 : ∀ i, (ρ i).totalDegree ≤ c
  w965315 : Δ.totalDegree ≤ c
  support : ∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
    ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))
  w126570 : ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
    Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
      Ideal.span {X (.inr none) * rename .inl Δ - 1}

namespace v754175
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : v754175 ι κ c p) (K : Type) [Field K]

def shift : w007973 K 2 ι →ₐ[K] w007973 K 2 (ι ⊕ Option κ) := ev K _ fun l =>
  w317477 p (fun _ : ι ⊕ Option κ => 2) K (.inl l) + WittVector.teichmuller p ((w418905 p K (S.η l)).coeff 0)

def w467127 : w300491 p (ι ⊕ Option κ) (Polynomial (Polynomial (w007973 K 2 ι)))
  | .inl l => WittVector.map (Polynomial.C.comp Polynomial.C) (w317477 p (fun _ : ι => 2) K l)
  | .inr none => WittVector.teichmuller p (Polynomial.C Polynomial.X)
  | .inr (some i) => WittVector.teichmuller p
      (Polynomial.X * Polynomial.C (Polynomial.C ((w418905 p K (S.ρ i)).coeff 0)))

def v209279 (A : w007973 K 2 ι) : w007973 K 2 ι :=
  ∑ j ∈ Finset.range p, Polynomial.eval ((w418905 p K S.Δ).coeff 0)
    (Polynomial.reflect (2 * p) ((ev K _ (S.w467127 K) (S.shift K A)).coeff j))

def w090194 : Ideal (w007973 K 2 (ι ⊕ Option κ)) :=
  Ideal.span (Set.range fun i : κ => (w418905 p K (X (.inr (some i)))).coeff 0) ^ p ⊔
    Ideal.span {(w418905 p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0}
end v754175

def w566902 (P : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (_ : v754175 ι κ c p) (K : Type)
    [Field K], Prop) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (S : v754175 ι κ c p)
  (K : Type) [Field K] [CharP K p], P ι κ c p S K

def w392683 : Prop := w566902 fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ s γ : ℝ), 0 ≤ t₀ → 0 ≤ s →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ w271546 p _ K τ γ,
    S.shift K A ∈ w271546 p _ K (Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)) γ

def w524374 : Prop := w566902 fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ w271546 p _ K τ γ, S.v209279 K A ∈ w271546 p _ K τ (γ + 4 * c * t₀)

def w907210 : Prop := w566902 fun _ _ _ _ _ p _ S K _ => IsLinearMap K (S.v209279 K) ∧
  ∀ h A, S.v209279 K (w899055 p K h * A) = w899055 p K h * S.v209279 K A

def w002206 : Prop := w566902 fun ι _ _ _ _ p _ S K _ => ∀ x : w300491 p ι K,
  w090242 (Set.range S.ρ) S.Δ x → ∀ A,
    ev K _ x (S.v209279 K A) = (aeval x S.Δ).coeff 0 ^ (2 * p) * ev K _ x A

def w926223 : Prop := w566902 fun ι κ _ _ _ p _ S K _ => ∀ i, ∀ j < 2,
  S.shift K ((w418905 p K (S.ρ i)).coeff j) - (w418905 (ι := ι ⊕ Option κ) p K (rename .inl (S.ρ i)) +
    WittVector.teichmuller p (-(w418905 (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0)).coeff j ∈
      S.w090194 K

def w180698 : Prop := w566902 fun _ _ _ _ c p _ S K _ => p ≠ 2 → (w418905 p K S.Δ).coeff 0 ≠ 0 →
  ∀ b, ∀ A ∈ w298735 p K S.ρ b, S.v209279 K A ∈ w175660 p K S.ρ (b + (9 * c + 2))

def w768826 : Prop := w856342 → w392683 → w524374
def w930431 : Prop := w856342 → w392683 → w002206
def w455648 : Prop := w856342 → w392683 → w926223 → w907210 → w524374 →
  w180698

theorem w674782 (weight : w392683) (w546284 : w907210) (relations : w926223)
    (degree : w768826) (value : w930431) (w061424 : w455648) : w110458 := by
  intro facts ι κ _ _ ρ Δ c hs h₁ h₂ p _ K _ _ hp h₀
  obtain ⟨η, h₃, h₄⟩ := hs p
  let S : v754175 ι κ c p := ⟨ρ, Δ, η, h₁, h₂, h₃, h₄⟩
  refine ⟨(w546284 ι κ c p S K).1.mk' _, fun τ t₀ γ ht hτ A hA => ?_, (w546284 ι κ c p S K).2,
    value facts weight ι κ c p S K, w061424 facts weight relations w546284 (degree facts weight) ι κ c p S K hp h₀⟩
  refine w606670.2 fun a ha => (w606670.1 (degree facts weight ι κ c p S K τ t₀ γ ht hτ A hA) a ha).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) ht]

end w439130.w250134.w618655
