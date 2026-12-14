module
public import P.M78463

@[expose] public section

namespace w313156

open NumberField Height MvPolynomial Module

def w719683 (d : ℕ) (e C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, v721114 β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      (∀ i, aeval x (ρ i) = 0) → (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ v721114 (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, w485692 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, w485692 β x b +
            (Real.log |(discr F : ℝ)| + C n)

def w402570 : Prop := ∀ d, ∃ e C, w719683 d e C

end w313156
