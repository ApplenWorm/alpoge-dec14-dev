import P.M85660

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

theorem w214141 (c : v174840) (ge : v775441) {O F κ : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field F] [PerfectField F] [Algebra O F] [IsFractionRing O F] [Field κ] [PerfectField κ]
    {g : ℕ} (τ : O →+* κ) (hτ : Function.Surjective τ) (C : w569116 O g) (hC : C.v225906)
    (hF : IsIntegrallyClosed (C.map (algebraMap O F)).ring) (hκ : IsIntegrallyClosed (C.map τ).ring) :
    C.w184541 fun _ : Unit => 1 := by
  intro L _ _ ρ
  have key : ∀ (k : Type) [Field k] [PerfectField k] (σ : O →+* k) (ρ' : k →+* L), (∀ a, ρ' (σ a) = ρ a) →
      IsIntegrallyClosed (C.map σ).ring → IsIntegrallyClosed (C.map ρ).ring := fun k _ _ σ ρ' h hk => by
    obtain rfl : ρ'.comp σ = ρ := RingHom.ext h
    exact (ge k g _ ((c.w930249.w814691 O g C hC).2.2.2.2.2.1 k σ).1 hk L ρ').1 ⟨(), by simp⟩
  refine iff_of_true ⟨(), by simp⟩ ?_
  by_cases h : RingHom.ker ρ = ⊥
  · have hi := (RingHom.injective_iff_ker_eq_bot ρ).2 h
    exact key F _ (IsFractionRing.lift hi) (IsFractionRing.lift_algebraMap hi) hF
  · have e : RingHom.ker τ ≤ RingHom.ker ρ := (IsLocalRing.ker_eq_maximalIdeal τ hτ).trans_le
      (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime ρ).isMaximal h)).ge
    exact key κ τ (τ.liftOfSurjective hτ ⟨ρ, e⟩) (RingHom.liftOfRightInverse_comp_apply _ _ _ _) hκ

end w439130.w705092.Field
