module

public import P.M82324

@[expose] public section

namespace w387988.w593100

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve

def w000510 (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, w588642 d (1 / (n + 1)) (A d n)

def w539357 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, w481361 (1 / (n + 1)) (K n)

def w452801 : ℕ := 80

def w809979 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 43 * A d 3599 + 3800

def w092971 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := 85 * g + w809979 A d * (g + 1)

def w999382 (d H : ℕ) : ℕ := (2 * 27 ^ (d * H)) ^ d

def w576438 (d c : ℕ) : ℕ := d * (2 * c + 1) ^ (d + 1)

def w779712 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  w999382 d (w092971 A d g)

def w930694 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := w576438 d (w779712 A d g)

def w813073 (k : ℕ) : ℕ := 2 ^ 1800 * k ^ 13

def w714859 (K : ℕ → ℕ) : ℕ := w813073 (K 82) + 1

def w288576 (A : ℕ → ℕ → ℕ) : ℕ := 3 ^ w809979 A 1

def w239272 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ w763110 W p → w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + C

def w453497 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    13 ≤ p → ¬ w763110 W p →
      ht (w420111 W) ≤ 85 * w824604 W + B (finrank ℚ F) * (1 + log |(discr F : ℝ)|)

def w255699 (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Set F :=
  {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = w420111 W ∧
    (∀ v ∉ S, v405730 v W ≤ 1) ∧ p.Prime ∧ 13 ≤ p ∧ ¬ w763110 W p}

def w074430 (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ℕ) : Prop :=
  (discr F).natAbs ≤ 2 ^ g ∧ ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g

def w166365 {F : Type} [Field F] (d c : ℕ) (x : F) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i, (P.coeff i).natAbs ≤ c) ∧
    Polynomial.aeval x P = 0

def w627834 (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    w074430 F S g → ∀ j ∈ w255699 F S, ht j ≤ H (finrank ℚ F) g

def w328126 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    w074430 F S g → ∀ j ∈ w255699 F S,
      w166365 (finrank ℚ F) (c (finrank ℚ F) g) j

def w896632 (m : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    w074430 F S g → (w255699 F S).encard ≤ m (finrank ℚ F) g

def w371115 (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ w445573 W →
    p.Prime → 13 ≤ p → w763110 (W.baseChange ℚ) p

def w000632 (M : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → p.Prime → 13 ≤ p →
    ¬ w763110 (W.baseChange ℚ) p → W.c₄.natAbs ^ 3 ≤ M ∧ W.Δ.natAbs ≤ M

def w202159 : Prop := w239272 w452801

def w644580 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, w000510 A → w453497 (w809979 A) ∧
    w627834 (w092971 A) ∧
    w328126 (w779712 A) ∧ w896632 (w930694 A)

def w916152 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, w000510 A →
    w000632 (w288576 A) ∧ w371115 (w288576 A + 1)

def w964401 : Prop :=
  ∀ K : ℕ → ℕ, w539357 K → w371115 (w714859 K)

def w913134 : Prop :=
  Computable w813073 ∧ ∀ A : ℕ → ℕ → ℕ, Computable₂ A → Computable (w809979 A) ∧
    Computable₂ (w092971 A) ∧ Computable₂ (w779712 A) ∧
    Computable₂ (w930694 A)

end w387988.w593100
