module
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988

open NumberField Module Polynomial

def w377823 (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

def w513210 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → w368095 F

def w345383 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def w798429 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → w707597 (f.eval (i : ℤ))

def w215380 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def w298221 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
      ∀ p ∈ S, MvPolynomial.eval (fun i => p i) P = 0

def w435275 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S → ¬ Dense S

def w237280 : Prop := w814531 → w345383

def w466493 : Prop := w814531 → w798429

def w912726 : Prop := w814531 → w215380

def w800985 : Prop := w513210 → w298221

def w146289 : Prop := w194214 → w298221

def w115075 : Prop := w194214 → w435275

end w387988
