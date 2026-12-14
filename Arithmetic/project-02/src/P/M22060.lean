import P.M45603

namespace w439130.w893729.v037641

open Module

def v783589 (p : ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N],
    w626514 K W N → Prop) : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module ℚ N] (Z : w626514 K W N), Z.v602443 → p K W N Z

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] (Z : w626514 K W N)

def v201174 (s : ℝ) (A A' : Submodule K W) : ℝ := Z.B Z.H (Z.c A' - Z.c A) + s * Z.B Z.f (Z.c A' - Z.c A)

noncomputable def w739387 (A A' : Submodule K W) : ℝ :=
  v857391 A A' * (Z.ch A' - Z.ch A) - Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)

def q (D : N) : ℝ := Z.B Z.H D ^ 2 - Z.B Z.H Z.H * Z.B D D

def v185394 : Prop := v783589 fun _ _ N _ _ _ _ _ Z => 0 < Z.B Z.f Z.H ∧
  (∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2) ∧
  (∀ P D, 0 < Z.B P P → 0 < Z.B Z.f P → 0 < Z.B D D → 0 ≤ Z.B P D → 0 < Z.B Z.f D) ∧
  ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ), (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2

def w164883 : Prop := v783589 fun _ _ _ _ _ _ _ _ Z => ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' →
  v857391 A A' ≤ r → (∀ A'', A ≤ A'' → A'' ≤ A' → v857391 A A' * v201174 Z s A A'' ≤ v857391 A A'' * v201174 Z s A A' + δ) →
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * w739387 Z A A' ≤ C * δ ^ 2

def w836705 : Prop := v783589 fun _ _ _ _ _ _ _ _ Z => ∀ A, A ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ (A₁ : Submodule _ _) (μ : ℝ), A < A₁ ∧
  v201174 Z 0 A A₁ = μ * v857391 A A₁ ∧ -η ≤ μ ∧ (∀ A'', A ≤ A'' → v201174 Z 0 A A'' ≤ (μ + η) * v857391 A A'') ∧
  (∀ A'', A₁ ≤ A'' → v201174 Z 0 A₁ A'' ≤ (μ + η) * v857391 A₁ A'') ∧ Z.B Z.H Z.H * w739387 Z A A₁ ≤ η

def v494048 : Prop := v783589 fun _ _ _ _ _ _ _ _ Z => ∀ (A : Submodule _ _) (a : ℝ),
  (∀ A'', A ≤ A'' → v201174 Z 0 A A'' ≤ a * v857391 A A'') → Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * v201174 Z 0 A ⊤

def v234420 : Prop := v783589 fun K W _ _ _ _ _ _ Z => ∀ (Q : Submodule K W) (a : ℝ), finrank K Q = 2 → ∃ C : ℝ, 0 < C ∧
  ∀ X, 0 ≤ Z.B X X → |Z.B Z.H X| ≤ a → ∀ m : ℕ, 0 < m → ∀ l : Fin m → Submodule K W,
    (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) → ∀ E, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X → Z.w618655 E →
      -C ≤ Z.B E E ∧ Z.B Z.H E ≤ C

def w209440 : Prop := v783589 fun K W _ _ _ _ _ _ Z => ∀ Q : Submodule K W, finrank K Q = 2 → 0 < Z.B (Z.c Q) (Z.c Q) →
  0 ≤ Z.B Z.H (Z.c Q) → 3 * Z.ch Q ≤ Z.B (Z.c Q) (Z.c Q)

def w140933 : Prop := v185394
def w063483 : Prop := v185394 → w164883
def w166426 : Prop := w164883 → w836705
def w695735 : Prop := v185394 → w836705 → v494048
def w933725 : Prop := v185394 → v234420
def w355470 : Prop := v185394 → v234420 → w209440
def w838271 : Prop := v185394 → w836705 → v494048 → w209440 → w803167

end w439130.w893729.v037641
