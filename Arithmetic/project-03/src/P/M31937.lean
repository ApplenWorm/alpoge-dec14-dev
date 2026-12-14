module
public import P.M08075
public import P.M97360
public import P.M49273
public import P.M07829
public import P.M61146
public import P.M77382

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w693223 {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : w247009 F δ) : Prop :=
  f.w461013 ∧ ∀ g M, f.v089376 g M → g.w461013 → f.size ≤ g.size

def w402463 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), w113220 G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, w693082 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (w315635 x) ≤ w809933 x + ε * w287236 x + C * (1 + log |(discr F : ℝ)|)

def w235772 : Prop := w351061.w477406 → w402463

def w873583 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ),
    w693223 f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.w504043 (u i)) →
      (∀ s, w693082 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ w287236 (choice f u s)

def w240950 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : w247009 F δ, f.w153270 B

def w579220 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : w247009 F δ, w693223 f → f.w153270 B) → w240950 F

def w878941 : Prop :=
  w562592 → w933987 → w676904 → w468787 → w402463 → v015779 →
    w579220 → w444563 → w811930 → w873583 → w597018 → v286976 →
      ∀ (F : Type) [Field F] [NumberField F], w240950 F

def w908796 : Prop := w873583 → v234420

end w439130.w165611
