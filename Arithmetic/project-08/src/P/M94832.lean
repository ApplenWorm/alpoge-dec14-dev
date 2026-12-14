module
public import P.M31420

@[expose] public section

namespace w439130.v262029.v131027

open w387988 w351061 IsDedekindDomain NumberField Real Matrix
open scoped MatrixGroups Classical

def w856857 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        σ ∈ L.fixingSubgroup ↔ ∀ T : w387988.w316265 W, p • T = 0 → w465311 W σ T = T

def w025345 : Prop := w293809 → w856857

def w735220 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), w903213 J →
    (g * J = J * g ∨ g * J = -(J * g)) → g ^ p = 1 → g = 1

def w190013 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), w903213 J →
    g.det = 1 → (g * J = J * g ∨ g * J = -(J * g)) → g ^ 3 = 1 → g = 1

def w032365 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → w158996 W p → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 →
      w698702 w (w420111 W) < 0 → (p : ℤ) ∣ w698702 w (w420111 W)

def w425734 : Prop :=
  w959810 → w293809 → w856857 → w735220 → w032365

def w760770 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (p : ℕ), p.Prime →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 → w698702 w x < 0 → (p : ℤ) ∣ w698702 w x) →
      w280357 x ≤ 1 / p * ht x + log p

def w124427 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ (T : w387988.w316265 W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      w465311 W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ w698702 w (w420111 W) → (12 : ℤ) ∣ w698702 w W.Δ

def w352669 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → w158996 W p → p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (6 * p : F) = 1 → 0 ≤ w698702 w (w420111 W) → 3 ∣ w698702 w W.Δ

def w357991 : Prop :=
  w124427 → w856857 → w190013 → w956258 → w447816 →
    w884543 → w726007 → w352669

end w439130.v262029.v131027
