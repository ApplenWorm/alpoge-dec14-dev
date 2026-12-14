import P.M26055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

def w293616 {K : Type} [Field K] {r : ℕ} (y : Fin r ⊕ Fin r → K) (σ : Equiv.Perm (Fin r ⊕ Fin r)) : K :=
  ∏ i, (y (σ (.inl i)) - y (σ (.inr i)))

def w336724 {K : Type} [Field K] {r : ℕ} (y : Fin r ⊕ Fin r → K) (σ : Equiv.Perm (Fin r ⊕ Fin r)) : K :=
  (∏ i, ∏ j ∈ Finset.Ioi i, (y (σ (.inl j)) - y (σ (.inl i)))) *
    ∏ i, ∏ j ∈ Finset.Ioi i, (y (σ (.inr j)) - y (σ (.inr i)))

def w480386 (r : ℕ) : Prop :=
  ∃ (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (C : ℝ) (B : ℕ), Θ ≠ 0 ∧
    ∀ (K : Type) [Field K] [NumberField K] (y : Fin r ⊕ Fin r → K), Function.Injective y →
      MvPolynomial.aeval y Θ ≠ 0 →
        Height.logHeight (w293616 y) / (Module.finrank ℚ K : ℝ) ≤
          13 / (2 * (r : ℝ)) * (Height.logHeight (w336724 y) / (Module.finrank ℚ K : ℝ)) +
            C * Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ B *
              (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)| / (Module.finrank ℚ K : ℝ))

def w085153 (de : ℕ) : Prop := 2 ≤ de → (∀ r, 16 ≤ r → w480386 r) → w524132 de

end w018216
