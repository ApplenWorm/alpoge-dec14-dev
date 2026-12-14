import P.M06805

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {F : Type} [Field F] [NumberField F] {w : FinitePlace F} {O : Subring F} (h : ∀ a, a ∈ O ↔ w a ≤ 1)
include h

theorem w234886 : O = (w.maximalIdeal.valuation F).integer := by
  ext a
  rw [h, Valuation.mem_integer_iff, ← w.norm_embedding_eq, FinitePlace.norm_embedding', ← NNReal.coe_one,
    NNReal.coe_le_coe, WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem w857624 : IsDiscreteValuationRing O := by
  obtain rfl := w234886 h
  infer_instance

theorem w549777 : IsFractionRing O F := by
  obtain rfl := w234886 h
  infer_instance

theorem w458470 {κ : Type} [Field κ] (τ : O →+* κ) (hτ : Function.Surjective τ) : Finite κ := by
  obtain rfl := w234886 h
  clear h
  generalize w.maximalIdeal = v at τ hτ
  have kill : ∀ a : (v.valuation F).integer, v.valuation F a < 1 → τ a = 0 := fun a ha => by
    rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal τ hτ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun u => ha.ne ((Valuation.integer.integers _).one_of_isUnit u)
  let σ : 𝓞 F →+* (v.valuation F).integer := (algebraMap (𝓞 F) F).codRestrict _ fun a => v.valuation_le_one a
  have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  refine Finite.of_surjective (Ideal.Quotient.lift v.asIdeal (τ.comp σ) fun a ha =>
    kill _ ((v.valuation_lt_one_iff_mem a).2 ha)) fun x => ?_
  obtain ⟨x, rfl⟩ := hτ x
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer x.2 1
  exact ⟨Ideal.Quotient.mk _ a, sub_eq_zero.1 ((map_sub τ (σ a) x).symm.trans (kill _ ha))⟩

end w439130.w705092.Field
