module
public import P.M63409

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module
open scoped Classical

def w326973 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (w420111 W)) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : w316265 W, p • T = 0 →
      w465311 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def w380342 : Prop :=
  w419614 → w954536 → w293809 → w956258 → w447816 → w884543 →
    w726007 → w326973

def w276062 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 → v.valuation F (w420111 W) ≤ 1) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : w316265 W, p • T = 0 →
      w465311 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def w993758 : Prop := w326973 → w276062 → w697638

end w387988
