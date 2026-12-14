module
public import P.M22951

@[expose] public section

namespace w387988

open w351061 NumberField Real Module
open scoped MatrixGroups Classical

def w728100 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, w900482 W p e ∧ ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v,
    w465311 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def w266255 (c γ d A D : ℕ) : ℕ :=
  w854032 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
    c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ

def w716228 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → w182528 W →
    p.Prime → B (finrank ℚ F) (discr F).natAbs < p → ¬ (p : ℤ) ∣ discr F → w728100 W p

def w856922 (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 → w182528 W → p.Prime → B < p → w728100 W p

def w731494 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    ¬ (p : ℤ) ∣ discr F → w763110 W p → w728100 W p

def w037496 : Prop := w956258 → w447816 → w884543 → w726007 → w731494

def w472203 : Prop :=
  w870171 → w731494 → ∀ (c γ : ℕ) (A : ℕ → ℕ), w197177 c γ →
    (∀ d, w588642 d (1 / 100) (A d)) → w716228 (fun d D => w266255 c γ d (A d) D) ∧
      w856922 (w266255 c γ 1 (A 1) 1)

def w382114 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    ¬ IsIntegral ℤ (w420111 W) → w182528 W) ∧ ¬ w182528 (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ)

end w387988
