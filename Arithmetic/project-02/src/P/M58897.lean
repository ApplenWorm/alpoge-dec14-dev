import P.M59825
import P.M23492

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

namespace v760493
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : v760493 F K g)

private theorem v504438 (R : Type) [CommRing R] [Algebra R K] (f : K) :
    f ∈ Algebra.adjoin R {D.φ.1} ↔ f ∈ Submodule.span R (Set.range fun i : ℕ => (D.φ ^ i).1) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  simp

private theorem w920919 : LinearIndependent D.κ fun i : ℕ => D.ρ (D.φ ^ i) := by
  have := (Polynomial.basisMonomials D.κ).linearIndependent.map' (Polynomial.aeval (D.ρ D.φ)).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 D.w152239.1))
  simpa [Function.comp_def] using this

theorem v384259 {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) (hV : f ∈ D.V) :
    f ∈ Algebra.adjoin D.O {D.φ.1} := by
  exact (D.v504438 _ _).2 (w815468 D.w281753 D.w438523 D.w920919
    (fun a h => (D.w509576 a).1 h) ((D.v504438 _ _).1 hf) hV)

theorem w619847 {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) :
    ∃ a : F, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  exact w498800 D.w281753 D.w438523 D.w920919 ((D.v504438 _ _).1 hf)

theorem w625975 {f : K} (hf : f ∈ F⟮D.φ.1⟯) : ∃ q ∈ Algebra.adjoin D.O {D.φ.1},
    D.V.valuation q = 1 ∧ q * f ∈ Algebra.adjoin F {D.φ.1} := by
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain rfl | h0 := eq_or_ne q 0
  · exact ⟨1, one_mem _, map_one _, by simp⟩
  obtain ⟨a, ha⟩ := D.w619847 hq
  have w573381 : D.V.valuation (algebraMap F K a⁻¹ * q) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ ((map_ne_zero _).2 h0)]
  refine ⟨_, D.v384259 (mul_mem (algebraMap_mem _ _) hq) ((D.V.valuation_le_one_iff _).1 w573381.le), w573381, ?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ h0]
  exact mul_mem (algebraMap_mem _ _) hp

theorem w850157 (f : D.V) (hf : f.1 ∈ (algebraMap F⟮D.φ.1⟯ K).range) :
    D.ρ f ∈ (algebraMap D.κ⟮D.ρ D.φ⟯ D.L).range := by
  obtain ⟨⟨x, hx⟩, e⟩ := hf
  obtain rfl : x = f.1 := e
  obtain ⟨q, hq, w573381, hp⟩ := D.w625975 hx
  let Q : D.V := ⟨q, D.w733639 hq⟩
  have h0 : D.ρ Q ≠ 0 := fun h => ((D.w281753 Q).1 h).ne w573381
  refine ⟨⟨D.ρ f, IntermediateField.mem_adjoin_iff_div.2 ⟨_, D.w873326 (Q * f)
    (D.v384259 hp (Q * f).2), _, D.w873326 Q hq, ?_⟩⟩, rfl⟩
  rw [map_mul, mul_div_cancel_left₀ _ h0]

end v760493

end w439130.w705092.Field
