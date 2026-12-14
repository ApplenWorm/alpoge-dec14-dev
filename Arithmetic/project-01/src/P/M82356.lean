module
public import P.M91011

@[expose] public section

noncomputable section
namespace w439130.w759970
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def v095923 (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
def w546613 (a b c u : Fin 2 → F) : F := v095923 a u * v095923 b c / (v095923 a b * v095923 u c)
def w693082 {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → v095923 (x i) (x j) ≠ 0
def w284211 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F := w546613 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
def w315635 {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, v095923 (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure w247009 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace w247009
variable {δ : ℕ} (f : w247009 F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def w504043 (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ v095923 (f.lift^[i] x) (f.lift^[j] x) = 0
def w153270 (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.w504043 P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def v089376 (g : w247009 F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def w461013 : Prop := f.w504043 ![0, 1] ∧ f.w504043 ![1, 1] ∧ f.w504043 ![1, 0]
def v379691 : Prop := f.w461013 ∧ ∀ g M, f.v089376 g M → g.w461013 → f.size ≤ g.size
def v645707 : Prop := f.v379691 ∧ IntermediateField.adjoin ℚ {t : F | f.w504043 ![t, 1]} = ⊤
end w247009

def w165611 : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : w247009 F δ, f.w153270 B
def w887588 : Prop := ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F], ∃ B, ∀ f : w247009 F δ, f.w153270 B
def w301423 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], ∃ B : ℕ,
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B
def w139791 : Prop := ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], finrank ℚ F = d →
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B

variable [NumberField F] {k : ℕ}
def w809933 (x : Fin k → Fin 2 → F) : ℝ := ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
  (_ : ∃ q, v.valuation F (w284211 x q) ≠ 1), log (Ideal.absNorm v.asIdeal)
def w287236 (x : Fin k → Fin 2 → F) : ℝ := ∑ q, logHeight₁ (w284211 x q)
def w113220 (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

def w361094 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), w113220 G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, w693082 x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (w315635 x) ≤ w809933 x + ε * w287236 x + log |(discr F : ℝ)| + C
def w402463 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), w113220 G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, w693082 x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (w315635 x) ≤ w809933 x + ε * w287236 x + C * (1 + log |(discr F : ℝ)|)
def v015779 : Prop := ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F),
  w693082 x → w287236 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (w315635 x) - w809933 x) +
    10 * k ^ 2 * w809933 x + C * finrank ℚ F
def v760493 : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : w247009 F δ, f.v645707 → f.w153270 B) → w165611
def w173131 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ B : ℕ), 2 ≤ B →
  (∀ f : w247009 F δ, f.v379691 → f.w153270 B) → ∀ f : w247009 F δ, f.w153270 B
def w444563 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ) x,
  f.w504043 x → logHeight x ≤ C * f.size
def v647082 : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
def w811930 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ)
  (x : Fin (δ ^ j) → Fin 2 → F), w693082 x → (∀ i, f.w504043 (x i)) → w809933 x ≤ C * δ ^ j * j * f.size
def choice {δ : ℕ} (f : w247009 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
def v234420 : Prop := ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ),
  f.v379691 → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.w504043 (u i)) →
    (∀ s, w693082 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ w287236 (choice f u s)
def w597018 : Prop := ∀ δ, 1 ≤ δ → ∀ k e, ∃ B, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, w113220 G e →
  ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ), ¬ f.w153270 B → ∃ u : Fin k → Fin 2 → F,
    (∀ i, f.w504043 (u i)) ∧ ∀ s, w693082 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
def v286976 : Prop := ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {t : F | logHeight₁ t ≤ J}.encard ≤ B
def w198344 : Prop := w361094 → v015779 → v760493 → w444563 → v647082 → w811930 → v234420 → w597018 →
  v286976 → w165611
def w066298 : Prop := w402463 → v015779 → w173131 → w444563 → w811930 → v234420 → w597018 →
  v286976 → w887588
def w575406 : Prop := (w351061.w818979 → w361094) ∧ (w351061.w477406 → w402463)
def w496013 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : ℕ),
  (∀ f : w247009 F 4, f.w153270 B) → ∀ (E : WeierstrassCurve F) [E.IsElliptic],
    {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ (2 * B : ℕ)
end w439130.w759970
