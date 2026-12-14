import Mathlib
set_option autoImplicit false

namespace w249175.P.w197264
open Polynomial

theorem v417229 {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] [Algebra K E] [Algebra K L] [Algebra L E'] (ψ : E →+* E') {x : E}
    (hx : IsAlgebraic K x) {y : L} (hy : aeval y (minpoly K x) = 0) (h1 : ψ.comp (algebraMap K E) = (algebraMap L E').comp (algebraMap K L))
    (h2 : letI := (algebraMap K E).toAlgebra; letI := (algebraMap L E').toAlgebra
      ∀ (n : ℕ) (v : Fin n → E), LinearIndependent K v → LinearIndependent L (ψ ∘ v)) : x ∈ Set.range (algebraMap K E) := by
  rw [toAlgebra_algebraMap, toAlgebra_algebraMap] at h2
  have li := Fintype.linearIndependent_iff.1 (h2 _ _ (linearIndependent_pow (K := K) x))
  have key : ∀ q : L[X], q.natDegree < (minpoly K x).natDegree → aeval (ψ x) q = 0 → q = 0 := fun q hq e => by
    rw [aeval_eq_sum_range' hq, Finset.sum_range] at e
    ext i
    by_cases hi : i < (minpoly K x).natDegree
    · exact li (fun i => q.coeff i) (by simpa using e) ⟨i, hi⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨h, hh⟩ : X - C y ∣ (minpoly K x).map (algebraMap K L) := dvd_iff_isRoot.2 (by rwa [IsRoot, eval_map_algebraMap])
  have h0 : h ≠ 0 := fun e => ((minpoly.monic hx.isIntegral).map (algebraMap K L)).ne_zero (by rw [hh, e, mul_zero])
  have hd : (minpoly K x).natDegree = 1 + h.natDegree := by
    rw [← natDegree_map (algebraMap K L), hh, natDegree_mul (X_sub_C_ne_zero y) h0, natDegree_X_sub_C]
  have z : aeval (ψ x) (X - C y) * aeval (ψ x) h = 0 := by
    rw [← map_mul, ← hh, aeval_def, eval₂_map, ← h1, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  refine minpoly.natDegree_eq_one_iff.1 ?_
  by_contra hn
  rcases mul_eq_zero.1 z with z | z
  · exact X_sub_C_ne_zero y (key _ (by rw [natDegree_X_sub_C]; omega) z)
  · exact h0 (key _ (by omega) z)

theorem w265198 {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E] {x : E} (hx : IsAlgebraic K x) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (y : L), aeval y (minpoly K x) = 0 := by
  have := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  exact ⟨IntermediateField.adjoin K {x}, inferInstance, .of_module_finite K _, inferInstance, _, IntermediateField.aeval_gen_minpoly K x⟩

end w249175.P.w197264
