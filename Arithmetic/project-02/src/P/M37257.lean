import P.M29161

noncomputable section

namespace w439130.w893729

open CategoryTheory AlgebraicGeometry NumberField KaehlerDifferential w285463

def w042498 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (v : AbsoluteValue F ℝ)
  (O : ValuationSubring F) (ν : ℕ) (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ →
  (∀ a, a ∈ O ↔ v a ≤ 1) → w521055 C O ν t i → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (v996365 t a) = algebraMap F C.field a) ∧ ∀ (U : 𝒳 → 𝒳.Opens) (θ : 𝒳 → Ω[𝒳.functionField⁄Base t])
      (x : 𝒳.functionField), (∀ y, y ∈ U y ∧ w290935 t (U y) (θ y)) → Transcendental F (e x) →
        ∃ u : 𝒳 → 𝒳.functionField, (∀ y, θ y ≠ 0 ∧ D (Base t) _ x = u y • θ y) ∧ ∀ (m : ℕ) (s : 𝒳.functionField),
          e s • v440608 F m (D F _ (e x)) ∈ C.w112251 ∅ m ∧ w931088 (e s • v440608 F m (D F _ (e x))) v ↔
            ∀ y, s * u y ^ m ∈ v124024 (U y)

end w439130.w893729
