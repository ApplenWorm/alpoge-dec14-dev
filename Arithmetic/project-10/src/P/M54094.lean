module
public import P.M82343

@[expose] public section

noncomputable section
namespace w439130.V.w214750
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655

def w291154 (e C : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), v732650 ρ x v →
      w536890 (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, w015344 x v (a w) ≠ 0) → (∀ w, w015344 x v (b w) ≠ 0) →
        w449595 (w015344 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + C g

def w965511 (e C : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ x : Fin n → F, w536890 (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      ((∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), w874488.w370835 w) +
        Real.log |(discr F : ℝ)|) + C g

def w622430 (e C : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : w874488.v748001 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w260337 g P T → w855163 g 𝒞 →
    (∀ i, v992012 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, w440010 P.x y →
      w536890 (e g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.w372658 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g

end w439130.V.w214750
