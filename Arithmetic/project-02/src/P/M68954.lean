module
public import P.M48503
public import P.M80894

@[expose] public section

noncomputable section
namespace w387988.w430892.w842550
open NumberField Module Height

theorem w428660 {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra F F'] (x : F) :
    w351061.ht (algebraMap F F' x) = w351061.ht x := by
  haveI : Module.Finite F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  have hF : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hF' : (finrank F F' : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := F) (M := F')).ne'
  have w795580 : finrank ℚ F' = finrank ℚ F * finrank F F' := (Module.finrank_mul_finrank ℚ F F').symm
  have w428092 : logHeight₁ (algebraMap F F' x) = finrank F F' * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← w056450.w469177]
    congr 1
    funext i
    fin_cases i <;> simp
  show logHeight₁ (algebraMap F F' x) / finrank ℚ F' = logHeight₁ x / finrank ℚ F
  rw [w428092, w795580]
  push_cast
  field_simp

theorem w896710 {F : Type} [Field F] [NumberField F] {n : Type} [Fintype n] (y : n → F) :
    Height.logHeight y ≤ finrank ℚ F * ∑ l, w351061.ht (y l) := by
  classical
  have hF : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  let x : n → Fin 2 → F := fun l => ![y l, 1]
  have hx : ∀ l, x l ≠ 0 := fun l h => by simpa [x] using congrFun h 1
  let pick : n → n → Fin 2 := fun l a => if a = l then 0 else 1
  have hy : (fun I : n → Fin 2 => ∏ a, x a (I a)) ∘ pick = y := by
    funext l
    simp only [Function.comp_apply, pick, x]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have key : logHeight y ≤ ∑ l, logHeight₁ (y l) := by
    have h := logHeight_comp_le pick (fun I : n → Fin 2 => ∏ a, x a (I a))
    rw [hy, logHeight_fun_prod_eq hx] at h
    simpa [x, logHeight₁_eq_logHeight] using h
  show logHeight y ≤ finrank ℚ F * ∑ l, logHeight₁ (y l) / finrank ℚ F
  rw [← Finset.sum_div, mul_div_cancel₀ _ hF]
  exact key

end w387988.w430892.w842550
