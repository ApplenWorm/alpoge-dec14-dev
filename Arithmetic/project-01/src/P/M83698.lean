import P.M42693
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

def v160468 : Prop := ∀ (S : w911996 w687479) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (T : w436027 S Ω) (c : ℕ),
  T.w922525 c → ∀ e₀ θ J₀, ∃ J ≥ J₀, ∃ β u₀, ∀ u ≥ u₀, T.v405171 u β → ∃ (n : ℕ) (g : T.w284578 u), 0 < n ∧ g ≠ 0 ∧
    (g : Ω) ∈ T.A u n ∧ ∀ v, T.w767388 u J e₀ θ v → v.w961495 g (θ * n : ℕ)
