import Mathlib
import P.M28223
import P.M72940
import P.M55562

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w849443.w833799

open IntermediateField

noncomputable section

theorem w856607 (u v : ℂ) (hu : IsAlgebraic ℚ u) (w573381 : IsAlgebraic ℚ v) :
    w733392.v818239 (u * v) ≤ w733392.v818239 u + w733392.v818239 v := by
  have hu' : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu
  have hv' : IsIntegral ℚ v := isAlgebraic_iff_isIntegral.mp w573381
  have w007513 : ∀ x ∈ ({u, v} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | hx
    · exact hu'
    · rw [Set.mem_singleton_iff.mp hx]; exact hv'
  haveI : Finite ({u, v} : Set ℂ) := ((Set.finite_singleton v).insert u).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ ({u, v} : Set ℂ)) := finiteDimensional_adjoin w007513
  haveI : NumberField (adjoin ℚ ({u, v} : Set ℂ)) := {}
  let u' : adjoin ℚ ({u, v} : Set ℂ) := ⟨u, subset_adjoin ℚ _ (Set.mem_insert u _)⟩
  let v' : adjoin ℚ ({u, v} : Set ℂ) :=
    ⟨v, subset_adjoin ℚ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have h1 : w733392.v818239 u = Height.logHeight₁ u' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    w733392.G.w457279.w406654 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) u'
  have h2 : w733392.v818239 v = Height.logHeight₁ v' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    w733392.G.w457279.w406654 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) v'
  have h3 : w733392.v818239 (u * v) = Height.logHeight₁ (u' * v') /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    w733392.G.w457279.w406654 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) (u' * v')
  have hd : (0 : ℝ) < (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') hd.le

end

end w211692.w849443.w833799

namespace w211692.w849443

theorem w197112 : w211692.w849443.w984777 :=
  fun u v hu w573381 => w211692.w849443.w833799.w856607 u v hu w573381

end w211692.w849443
