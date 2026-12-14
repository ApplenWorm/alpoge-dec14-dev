module
public import P.M35681

@[expose] public section

namespace w387988

open w351061 NumberField Real Module
open scoped Classical

def w697638 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : w316265 W, p • T = 0 →
      w465311 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def w991010 : Prop :=
  w419614 → w954536 → w293809 → w956258 → w447816 → w884543 →
    w726007 → w697638

def w212785 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    w336002 ≤ p → 720 * finrank ℚ F < p → ¬ w763110 W p →
      ht (w420111 W) ≤ log p ^ 21 ∨ w647290 (w420111 W / 1728) ≤ 47 / 48 * ht (w420111 W) + log p ^ 4

def w399979 : Prop :=
  w293809 → w912795 → w634010 → w033629 → w878901 → w017667 →
    w308041 → w697638 → w339591 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ w763110 W p → w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + 80) →
      w212785

def w311023 : Prop :=
  w212785 → w731494 → ∀ (c γ : ℕ) (A : ℕ → ℕ), 360 ≤ c → 1 ≤ γ →
    w197177 c γ → (∀ d, w588642 d (1 / 100) (A d)) →
      w716228 (fun d D => w266255 c γ d (A d) D) ∧
        w856922 (w266255 c γ 1 (A 1) 1)

end w387988
