module
public import P.M24409
public import P.M95185

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField Module Polynomial w351061 w439130.V.w618655

def w302087 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def w727275 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable → ¬ ∀ i : ℕ, i < M r → w707597 (f.eval (i : ℤ))

def w378613 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M r, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def w792980 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def w195117 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def w110936 (M : ℕ) : Prop :=
  ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def w693005 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := w128037 (w034933 C) 5

def w160826 (G : ℕ → ℕ) : Prop :=
  ∀ g d J : ℕ, d ≤ g → J ≤ g → v084879 (w596286 J) d 1 fun L => L / d + (G g : ℝ)

def w501340 : Prop := ∀ G G', Lift G G' → w023618 G → w160826 G'

def w751052 (G : ℕ → ℕ) : Prop :=
  ∀ (g J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → J ≤ g →
    ∀ (p : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → p.leadingCoeff * p.discr ∣ D → aeval x p = 0 →
    (∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0 ∧ w711968 D (p.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + G g

def w078351 : Prop := ∀ G G', Lift G G' → w160826 G → w751052 G'

def w677964 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → p.natDegree ≤ r → p.discr ≠ 0 → c ≠ 0 →
    c ∣ (r.factorial : ℤ) → (∀ i : ℕ, i < G r → p.eval (i : ℤ) ≠ 0 ∧
      w711968 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))) →
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ G r

def w338904 : Prop := ∀ G G', Lift G G' → w751052 G → w677964 G'

def w300285 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → 1 ≤ p.natDegree → p.natDegree ≤ r →
    p.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) → ¬ ∀ i : ℕ, i < G r → p.eval (i : ℤ) = 0 ∨
      w711968 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))

def w060590 : Prop := ∀ G G', Lift G G' → w677964 G → w300285 G'

def w288734 : Prop :=
  ∀ G, w300285 G → w727275 G ∧ w302087 (G 2)

def w748571 : Prop := ∀ G, w300285 G → w378613 G

def w628072 : Prop :=
  ∀ G G', Lift G G' → w300285 G → w792980 G' ∧ w110936 (G' 3)

end w387988.w206840
