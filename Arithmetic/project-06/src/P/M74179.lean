module
public import P.M43139

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
structure w939033 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L)) (u : L) (W : WeierstrassCurve L)
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (ρ : Option (ZMod p) → F) : Prop where
  w982104 : 5 ≤ p
  good : w136318 (P.valuation L) W
  injective : Function.Injective e
  w134930 : ∀ r : F, w698702 P (algebraMap F L r) = Nat.card (w591027 F P) * w698702 v r
  ratio : ∀ c, algebraMap F L (ρ c) = w546650 W p (e (w939541 p c))
  w033390 : ∑ c, w698702 v (ρ c) = -12 * w698702 v (p : F)
  w920478 : ∀ c, w698702 v (ρ c) ≤ 0
  w096277 : 0 < w698702 v (p : F)
  scalar : ∀ σ ∈ w591027 F P, σ u = u →
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  card_le : Nat.card (w591027 F P) ≤
    12 * Nat.card ↥(w591027 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u)

end w387988
