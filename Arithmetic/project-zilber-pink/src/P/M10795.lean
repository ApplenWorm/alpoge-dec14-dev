module
public import P.M39483
public import P.M06785
public import P.M35908
public import P.M49949

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open MvPolynomial Matrix

def w100988 (g M : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → w935068 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
    (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), w137641 τ₁ → w137641 τ₂ →
    w011706 M τ₁ z₁ s₁ t₁ = w011706 M τ₂ z₂ s₂ t₂ →
    s₁ ^ 2 * t₁ ^ (g + 1) * w938599 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * w938599 M τ₂ z₂ I

def w542819 (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → w935068 g M, ContinuousOn (w377082 M I) (w802678 g M)

def w145131 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
    (∃ c, w304546 M τ z₀ c ≠ 0) →
    ∃ (d : ℕ) (𝒢 : w969611 (w935068 g M ⊕ w935068 g M) d)
      (h : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ),
      𝒢.v381033 (w211493 g M) h ∧
      (∀ x ∈ zeroLocus ℂ (w211493 g M), eval x h ≠ 0 → x ∈ w802678 g M) ∧
      eval (𝒢.v812463 (w200916 M τ z₀)) 𝒢.w739387 ≠ 0

def w961956 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (I : Option (Fin g) → w935068 g M) (b : w935068 g M),
      w667951 M τ b ≠ 0 → (∃ z, w938599 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) (d e : ℕ),
        w002600 A d e ∧ w002600 B d e ∧ w169616 M I b A B ∧
          ∃ z, eval (w200916 M τ z) B ≠ 0 ∧ w938599 M τ z I ≠ 0

def w219415 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (I : Option (Fin g) → w935068 g M) (b : w935068 g M),
      w667951 M τ b ≠ 0 → (∃ z, w938599 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ w101956 M) ∧ (∀ m, B.coeff m ∈ w101956 M) ∧
        w002600 A d e ∧ w002600 B d e ∧ w169616 M I b A B ∧
          ∃ z, eval (w200916 M τ z) B ≠ 0 ∧ w938599 M τ z I ≠ 0

def w406385 (g M : ℕ) : Prop :=
  ∀ x ∈ zeroLocus ℂ (w211493 g M),
    (∃ T : Finset (w935068 g M), w699993 M T ∧
      eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) →
    (∃ c : w935068 g M, x (Sum.inr c) ≠ 0) → x ∈ w399290 g M

def w100777 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
    (∃ c, w304546 M τ z₀ c ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (w200916 M τ z₀),
      ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), w137641 τ' →
        w011706 M τ' z s r ∈ O →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), w137641 τ'' ∧
          w011706 M τ'' z' s' r' = w011706 M τ' z s r ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def w679792 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ f : Frame g M, w593078 M τ f ≠ 0

def w028479 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → w935068 g M, w938599 M τ z I ≠ 0

def w994254 (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, w700251 c (w078386 γ τ)

def w486979 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ w994254 g (c g)

def w168025 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → 0 < N g M ∧ w220811 g M (N g M)

end w439130.w611278.w960567
