module
public import P.M94832

@[expose] public section

namespace w439130.v262029.v131027

open w387988 IsDedekindDomain NumberField
open scoped Classical

def w554439 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    (∀ (T : w387988.w316265 W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      w465311 W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ w698702 w (w420111 W) → 3 ∣ w698702 w W.Δ

def w874962 : Prop := w293809 → w954536 → w554439

def w907703 : Prop :=
  w554439 → w856857 → w190013 → w956258 → w447816 →
    w884543 → w726007 → w352669

end w439130.v262029.v131027
