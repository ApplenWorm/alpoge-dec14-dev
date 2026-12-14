import Mathlib
import P.M90011

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G

open Polynomial

theorem w662084 : w099071.G.w688363.w462381 := by
  intro F hF r hr
  have := hF
  set E : IntermediateField F ℂ := IntermediateField.adjoin F {r} with hE
  have hint : IsIntegral F r := by
    refine ⟨X ^ 2 - C (⟨r ^ 2, hr⟩ : F), monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hint
  have w795580 : Module.finrank F E ≤ 2 := by
    rw [hE, IntermediateField.adjoin.finrank hint]
    have h1 := minpoly.degree_le_of_ne_zero (A := F) (x := r) (p := X ^ 2 - C (⟨r ^ 2, hr⟩ : F))
      (X_pow_sub_C_ne_zero (by norm_num) _) (by simp)
    rw [degree_X_pow_sub_C (by norm_num)] at h1
    exact natDegree_le_iff_degree_le.mpr (by exact_mod_cast h1)
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  have w102971 : Module.finrank ℚ F * Module.finrank F E = Module.finrank ℚ E :=
    Module.finrank_mul_finrank ℚ F E
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (IntermediateField.mem_restrictScalars ℚ).mpr (E.algebraMap_mem ⟨x, hx⟩)
  · exact (IntermediateField.mem_restrictScalars ℚ).mpr (IntermediateField.mem_adjoin_simple_self F r)
  · exact (inferInstance : FiniteDimensional ℚ E)
  · show Module.finrank ℚ E ≤ 2 * Module.finrank ℚ F
    rw [← w102971]
    nlinarith [Nat.zero_le (Module.finrank ℚ F)]

end w099071.G
