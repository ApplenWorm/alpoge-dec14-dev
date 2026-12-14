module
public import P.M89109

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open MvPolynomial

abbrev w111218 (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev w549288 (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ w111218 N q r₁ ⊕
    (w111218 N q r₁ × Fin N × Fin (N - 1)) ⊕ w111218 N q r₁ ⊕ Fin 8

namespace w549288
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : w549288 N q d r₁ := .inl (b, i)
abbrev f670928 (ρ : Fin d) : w549288 N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : w549288 N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : w549288 N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : w111218 N q r₁) : w549288 N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : w111218 N q r₁) (i : Fin N) (b : Fin (N - 1)) : w549288 N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : w111218 N q r₁) : w549288 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev v122109 (k : Fin 8) : w549288 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev w456816 : w549288 N q d r₁ := v122109 0
abbrev v034202 : w549288 N q d r₁ := v122109 1
abbrev v054334 : w549288 N q d r₁ := v122109 2
abbrev a : w549288 N q d r₁ := v122109 3
abbrev v337716 : w549288 N q d r₁ := v122109 4
abbrev g : w549288 N q d r₁ := v122109 5
abbrev v356608 : w549288 N q d r₁ := v122109 6
abbrev v356603 : w549288 N q d r₁ := v122109 7
end w549288

abbrev w813276 (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (w111218 N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def w754774 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (w549288 N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (w549288.y b j)

def w316436 (j : Fin N) : MvPolynomial (w549288 N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (w549288.y b (w539149 j i)) : MvPolynomial (w549288 N q d r₁) R))

def w203002 (G : w111218 N q r₁ → ℕ) (g : w111218 N q r₁) : MvPolynomial (w549288 N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (w549288.u g') ^ G g'

def w693312 (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (e : ℕ) (G : w111218 N q r₁ → ℕ) (w413139 : ℕ) : w813276 N q d r₁ → MvPolynomial (w549288 N q d r₁) R
  | .inl (ρ, i, b) => X (w549288.n ρ i b) - X (w549288.f670928 ρ) * w754774 R B (w546357 ρ) i b
  | .inr (.inl ρ) => X (w549288.n' ρ) - X (w549288.f670928 ρ) * X w549288.w456816
  | .inr (.inr (.inl k)) =>
    ![X w549288.v034202 - (∑ ρ : Fin d, X (w549288.f670928 ρ)) ^ e * X w549288.w456816,
      X w549288.v054334 - X w549288.v034202 * ∏ g : w111218 N q r₁, X (w549288.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * w754774 R B g.1 i b - X (w549288.u g) ^ (g.2 i : ℕ) * X (w549288.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : w111218 N q r₁, X (w549288.A g) * w203002 R G g) - C (M : R) ^ w413139,
      C (M₀ : R) * w316436 R j₁ - X w549288.g * X w549288.a,
      C (M₀ : R) * (w316436 R j₂ + C (w403562 : R) * w316436 R j₁) - X w549288.g * X w549288.v337716,
      X w549288.v356608 * X w549288.a + X w549288.v356603 * X w549288.v337716 - C (M₀ : R)] k
end

def w248012 {N q d r₁ : ℕ} : ℕ → w549288 N q d r₁
  | 0 => w549288.v054334
  | _ + 1 => w549288.v337716

end w439130.v447140.v804606
