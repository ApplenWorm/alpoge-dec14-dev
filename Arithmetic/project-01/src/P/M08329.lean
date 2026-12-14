import P.M15994
import P.M06849

noncomputable section
namespace w439130.w611278.Dual
open NumberField Module Height

namespace w041909

theorem w565551 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] (j : K →+* ℂ)
    {u v : ι → K} (hu : u ≠ 0) {l : ℂ} (h : ∀ a, j (u a) = l * j (v a)) : logHeight u = logHeight v := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have hva : v a ≠ 0 := by
    intro h0
    apply ha
    apply j.injective
    rw [h a, h0]
    simp
  have w110581 : j (v a) ≠ 0 := (map_ne_zero j).mpr hva
  have hc : u a / v a ≠ 0 := div_ne_zero ha hva
  have hu' : u = (u a / v a) • v := by
    funext b
    apply j.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, h]
    field_simp
  rw [hu', logHeight_smul_eq_logHeight v hc]

theorem w267814 {ι L F : Type} [Finite ι] [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] (x : ι → L) : logHeight (algebraMap L F ∘ x) / finrank ℚ F = logHeight x / finrank ℚ L := by
  have hL : (0 : ℝ) < finrank L F := Nat.cast_pos.2 finrank_pos
  rw [w439130.w056416.w469177, ← Module.finrank_mul_finrank ℚ L F, Nat.cast_mul,
    mul_comm (finrank ℚ L : ℝ), mul_div_mul_left _ _ hL.ne']

end w041909

open w041909 in
theorem w213641 : w041909 := by
  intro g R W L _ _ i y w713276 ⟨κ, hκ⟩ L' _ _ i' y' ⟨κ', hκ'⟩
  let f : L →ₐ[ℚ] ℂ := i.toRatAlgHom
  let f' : L' →ₐ[ℚ] ℂ := i'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange := LinearEquiv.finiteDimensional f.equivFieldRange.toLinearEquiv
  haveI : FiniteDimensional ℚ f'.fieldRange := LinearEquiv.finiteDimensional f'.equivFieldRange.toLinearEquiv
  let F : IntermediateField ℚ ℂ := f.fieldRange ⊔ f'.fieldRange
  haveI : NumberField F := ⟨⟩
  let ρ : L →ₐ[ℚ] F := (IntermediateField.inclusion le_sup_left).comp f.equivFieldRange.toAlgHom
  let ρ' : L' →ₐ[ℚ] F := (IntermediateField.inclusion le_sup_right).comp f'.equivFieldRange.toAlgHom
  letI : Algebra L F := ρ.toRingHom.toAlgebra
  letI : Algebra L' F := ρ'.toRingHom.toAlgebra
  have hρ : ∀ x, (algebraMap L F x : ℂ) = i x := fun x => rfl
  have w694965 : ∀ x, (algebraMap L' F x : ℂ) = i' x := fun x => rfl
  have w336326 : κ ≠ 0 := by
    rintro rfl
    exact w713276 (by simpa using hκ)
  have hy : algebraMap L' F ∘ y' ≠ 0 := by
    intro h0
    apply w713276
    rw [hκ']
    funext c
    have := congrArg (fun v : _ → F => (v c : ℂ)) h0
    simp only [Function.comp_apply, Pi.zero_apply, w694965] at this
    simp [this]
  have key : ∀ c, ((algebraMap L' F ∘ y') c : ℂ) = κ / κ' * ((algebraMap L F ∘ y) c : ℂ) := by
    intro c
    have e := congrFun (hκ.symm.trans hκ') c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e
    have w250405 : κ' ≠ 0 := by
      rintro rfl
      exact w713276 (by simpa using hκ')
    simp only [Function.comp_apply, hρ, w694965]
    rw [div_mul_eq_mul_div, eq_div_iff w250405]
    linear_combination -e
  have eq := w565551 F.val.toRingHom (v := algebraMap L F ∘ y) (l := κ / κ') hy key
  refine le_of_eq ?_
  rw [mul_div_assoc, mul_div_assoc, ← w267814 (F := F) y', ← w267814 (F := F) y, eq]

end w439130.w611278.Dual
