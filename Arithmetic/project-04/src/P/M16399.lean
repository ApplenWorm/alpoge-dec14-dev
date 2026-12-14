module
public import P.M93282

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

variable {g : ℕ}

def w330729 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, let w : Fin g → ℂ := fun j => n j + (u j : ℂ) / a
    exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))

def w905737 (m : Fin g → ℤ) : Fin g → ℂ := fun j => (m j : ℂ)

def w182735 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ (m : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + w905737 m) = f z ∧
      f (z + τ *ᵥ w905737 m) =
        exp (-(Real.pi * I * a * (w905737 m ⬝ᵥ τ *ᵥ w905737 m)) -
          2 * Real.pi * I * a * (w905737 m ⬝ᵥ z)) * f z

def w837763 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  Submodule.span ℂ {F | ∃ f h, w182735 a τ f ∧ w182735 b τ h ∧ F = f * h}

def w307526 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) : ℂ :=
  let w : Fin g → ℂ := fun j => d j + (u j : ℂ) / a - (v j : ℂ) / b
  exp (Real.pi * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) * (w ⬝ᵥ τ *ᵥ w))

def w067932 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

def w072645 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

def w078386 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  w067932 γ τ * (w072645 γ τ)⁻¹

def w700251 (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ min (τ i i).im (τ j j).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m) ∧
      ∀ i j, |(τ i j).re| ≤ 1 / 2

def w730529 (τ : Matrix (Fin g) (Fin g) ℂ) (t : w574215 g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  τ + ∑ p, t p • w629181 p

def w453003 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : w935068 g M → ℂ :=
  fun c => w667951 M τ c

def w479845 (g M : ℕ) : Set (w935068 g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ s : ℂ, x = s • w453003 M τ}

def w405514 (g M : ℕ) : Ideal (MvPolynomial (w935068 g M) ℂ) :=
  vanishingIdeal ℂ (w479845 g M)

def w451533 (M : ℕ) (c : w935068 g M) : Prop :=
  ∀ j, M ∣ 4 * (c.1 j : ℕ) ∧ M ∣ 4 * (c.2 j : ℕ)

def w581133 (M : ℕ) (c : w935068 g M) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => 4 * (c.1 j : ℕ) / M % 2, fun j => 4 * (c.2 j : ℕ) / M % 2)

def w699993 (M : ℕ) (T : Finset (w935068 g M)) : Prop :=
  (∀ c ∈ T, w451533 M c) ∧
    Set.BijOn (w581133 M) (T : Set (w935068 g M)) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}

def w787330 {M : ℕ} (T : Finset (w935068 g M)) : MvPolynomial (w935068 g M) ℂ :=
  ∏ c ∈ T, X c

def w588340 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) (y : ℂ) : ℂ :=
  (F.map (MvPolynomial.eval s)).eval y

structure w969611 (ι : Type) (d : ℕ) where
  coord : Fin d → MvPolynomial ι ℂ
  sep : MvPolynomial ι ℂ
  eqn : Polynomial (MvPolynomial (Fin d) ℂ)
  w739387 : MvPolynomial (Fin d) ℂ
  w136368 : ι → Polynomial (MvPolynomial (Fin d) ℂ)

namespace w969611

variable {ι : Type} {d : ℕ} (𝒢 : w969611 ι d)

def v812463 (x : ι → ℂ) : Fin d → ℂ := fun j => eval x (𝒢.coord j)

def v381033 (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) : Prop :=
  𝒢.eqn.Monic ∧ Irreducible 𝒢.eqn ∧ 𝒢.w739387 ≠ 0 ∧
    (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P) ∧
    (∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, w588340 E (𝒢.v812463 x) (x i) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, w588340 𝒢.eqn (𝒢.v812463 x) (eval x 𝒢.sep) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → eval x h ≠ 0 ∧
      ∀ i, eval (𝒢.v812463 x) 𝒢.w739387 * x i = w588340 (𝒢.w136368 i) (𝒢.v812463 x) (eval x 𝒢.sep)) ∧
    (∀ (s : Fin d → ℂ) (y : ℂ), eval s 𝒢.w739387 ≠ 0 → w588340 𝒢.eqn s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.v812463 x = s ∧ eval x 𝒢.sep = y) ∧
    ∀ s : Fin d → ℂ, eval s 𝒢.w739387 ≠ 0 → (𝒢.eqn.map (MvPolynomial.eval s)).Separable

end w969611

end w439130.w611278
