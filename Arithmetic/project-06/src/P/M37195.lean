module
public import P.M31937
public import P.M07829
public import P.M97360
public import P.M49273
public import P.M61146
public import P.M77382

@[expose] public section

noncomputable section

namespace w439130.w165611.w451509

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w495310 (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), w693082 x → (∀ i, f.w504043 (x i)) →
      w809933 x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size

def w364292 (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ) (x : Fin 2 → F),
    f.w504043 x → logHeight x ≤ (C δ : ℝ) * f.size

def w340219 (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J

def w628722 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def w703380 (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), w693082 x →
    w287236 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (w315635 x) - w809933 x) +
      10 * k ^ 2 * w809933 x + (C k : ℝ) * finrank ℚ F

def w275913 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ),
    f.v645707 → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.w504043 (u i)) → (∀ s, w693082 (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ w287236 (choice f u s)

def w908632 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ),
    w693223 f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.w504043 (u i)) → (∀ s, w693082 (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ w287236 (choice f u s)

def w862638 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, w113220 G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ), ¬ f.w153270 (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.w504043 (u i)) ∧ ∀ s, w693082 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

def w962195 (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'

def w588204 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : w247009 F δ, f.v645707 → f.w153270 (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : w247009 F δ, f.w153270 (w962195 B δ d)

def w411023 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : w247009 F δ, w693223 f → f.w153270 (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : w247009 F δ, f.w153270 (B δ + 2)

def w725886 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ w113220 G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, w693082 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (w315635 x) ≤ w809933 x + 1 / ((n : ℝ) + 1) * w287236 x + log |(discr F : ℝ)| +
          (C k d n : ℝ)

def w532220 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ w113220 G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, w693082 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (w315635 x) ≤ w809933 x + 1 / ((n : ℝ) + 1) * w287236 x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)

end w439130.w165611.w451509
