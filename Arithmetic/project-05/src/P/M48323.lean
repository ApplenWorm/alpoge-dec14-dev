module
public import P.M70298

@[expose] public section

noncomputable section

namespace w439130.w408040.w064542

open MvPolynomial _root_.Height

def w199437 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (b : Fin (r + 1)), w078202 z y ≠ 0 → z b ≠ 0 →
    ∃ (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (w078202 z y I)

def w269102 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : v329938 ρ)
    (n N₀ a D : ℕ) (τ : Fin D → Fin n → ℤ), N₀ ≤ (s.m + 1) * a → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (w996693 : Fin D → (Fin a → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, v732650 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ 1) →
      v (w459914 τ fun k => w153806 (w043340 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2).det *
          v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
        Λ * w438239 s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D) ∧
      (IsNonarchimedean v →
        v (w459914 τ fun k => w153806 (w043340 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2).det *
            v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
          w438239 s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D))

def w206330 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : AbsoluteValue F ℝ → ℝ), (∀ v, 1 ≤ c v) →
    (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => c v).Finite →
    ∃ C : ℝ, ∀ (α β γ δ : ℕ) (κ π : Type) [Fintype κ] [Fintype π] (u w : F) (Z : κ → F) (P : π → F), u ≠ 0 →
      w ≠ 0 → (∀ v, (v ∈ AdmissibleAbsValues.archAbsVal (K := F) ∨ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F)) →
        v u ^ α * (⨆ i, v (Z i)) ^ β ≤ c v * v w ^ γ * (⨆ i, v (P i)) ^ δ) →
      β * logHeight Z ≤ δ * logHeight P + C

def w705463 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : v329938 ρ), (∀ v, 1 ≤ w438239 s v) ∧
      (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => w438239 s v).Finite

end w439130.w408040.w064542
