import Mathlib

namespace w305717

open NumberField Height MvPolynomial IsDedekindDomain IntermediateField Module
open scoped WithZero

abbrev w340002 := AlgebraicClosure ℚ

section
variable (F : Type) [Field F] [Algebra w340002 F]

def v921748 := {v : Valuation F ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : w340002, a ≠ 0 → v (algebraMap w340002 F a) = 1}

def w541206 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : v921748 F →₀ ℤ, N ≤ D.degree →
  (finrank w340002 (Submodule.span w340002 {f : F | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def w650212 (G : MvPolynomial (Fin 2) w340002) : Prop :=
  Irreducible G ∧ (∀ u v : RatFunc w340002, aeval ![u, v] G = 0 → ∃ a b, u = RatFunc.C a ∧ v = RatFunc.C b) ∧
    ∃ (F : Type) (_ : Field F) (_ : Algebra w340002 F) (x y : F) (g : ℕ),
      Transcendental w340002 x ∧ w340002⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ w541206 F g

noncomputable def w939384 {R : Type} [CommRing R] (l : List (List R)) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range (l.getD j []).length,
    C ((l.getD j []).getD i 0) * X 0 ^ i * X 1 ^ j

def w588642 (n c : ℕ) : Prop := ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
  (a + b) ^ n ≤ c * (∏ p ∈ (a * b * (a + b)).primeFactors, p) ^ (n + 1)

noncomputable def w570589 {K : Type} [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)

def w165908 (K : Type) [Field K] [NumberField K] (n c : ℕ) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ (1 + 1 / n) * w570589 x + c

def v721114 (n : ℕ) (K : Type) [Field K] [NumberField K] : Prop := finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n

def w767388 [Primcodable w340002] : Prop := (Computable₂ fun a b : w340002 => a + b) ∧ Computable₂ fun a b : w340002 => a * b

def w256493 : Prop :=
  ∃ (E : List (List ℤ) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ g, w650212 (map (Int.castRingHom w340002) (w939384 g)) → ∃ n ∈ E g, 0 < n ∧ ∀ c, w588642 n c →
      ∀ x y : ℚ, aeval ![x, y] (w939384 g) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def w332342 : Prop :=
  ∀ [Primcodable w340002], w767388 → ∃ (E : List (List w340002) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ l, w650212 (w939384 l) → ∃ e ∈ E l, ∀ (n c : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002),
      e ≤ n → v721114 n K → w165908 K (2 * n + 1) c →
        ∀ x y : K, eval ![i x, i y] (w939384 l) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def w696925 : Prop := ∃ C : ℕ → ℕ, Computable C ∧ ∀ n, 0 < n → w588642 n (C n)

def w403962 : Prop := ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K], v721114 n K → w165908 K n (C n)

def w703583 : Prop :=
  ∃ A : List (List ℤ) →. List (ℤ × ℤ × ℤ), Partrec A ∧ ∀ g, w650212 (map (Int.castRingHom w340002) (w939384 g)) →
    ∃ out ∈ A g, ∀ x y : ℚ, aeval ![x, y] (w939384 g) = 0 ↔
      ∃ P ∈ out, P.2.2 ≠ 0 ∧ x = P.1 / P.2.2 ∧ y = P.2.1 / P.2.2

def v954533 : Prop :=
  ∀ [Primcodable w340002], w767388 → ∃ A : w340002 × List (List w340002) →. List (w340002 × w340002), Partrec A ∧
    ∀ α l, w650212 (w939384 l) → ∃ out ∈ A (α, l), ∀ x y,
      (x, y) ∈ out ↔ x ∈ ℚ⟮α⟯ ∧ y ∈ ℚ⟮α⟯ ∧ eval ![x, y] (w939384 l) = 0

def v918386 : Prop :=
  (∃ _ : Primcodable w340002, w767388) ∧ w256493 ∧ w332342 ∧ (w696925 → w703583) ∧ (w403962 → v954533)

end w305717
