import P.M12641
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
open Projectivization (mk)
def v957874 (t : Fin 2 → w687479) : w704041 w687479 1 := C (t 1) * X 0 - C (t 0) * X 1
theorem w591182 (t) : (v957874 t).IsHomogeneous 1 := ((isHomogeneous_X _ _).C_mul _).sub ((isHomogeneous_X _ _).C_mul _)
theorem w255639 {t u : Fin 2 → w687479} (h : t ≠ 0) (k : u ≠ 0) : eval u (v957874 t) = 0 ↔ mk w687479 u k = mk w687479 t h := by
  rw [Projectivization.mk_eq_mk_iff']
  simp only [v957874, map_sub, map_mul, eval_C, eval_X, sub_eq_zero]
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => by simp [← e]; ring⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨u i / t i, funext fun j => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hi).2 ?_)⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, (mul_comm _ _).trans (e.trans (mul_comm _ _)), (mul_comm _ _).trans (e.symm.trans (mul_comm _ _)), rfl]
theorem w077056 {t u : Fin 2 → w687479} (h : t ≠ 0) : ¬ w629898 (v957874 t) u := fun d => h (funext fun i => by
  have a := d.2 0
  have b := d.2 1
  fin_cases i <;> simp_all [v957874])
theorem w339601 {A B : w704041 w687479 1} {t} : w629898 (A * B) t ↔ w629898 A t ∨ w629898 B t ∨ eval t A = 0 ∧ eval t B = 0 := by
  by_cases a : eval t A = 0 <;> by_cases b : eval t B = 0 <;> simp [w629898, pderiv_mul, a, b]
theorem w287085 {G : w704041 w687479 1} {d : ℕ} (h : G.IsHomogeneous d) {c : w687479} (c0 : c ≠ 0) {t} : w629898 G (c • t) ↔ w629898 G t := by
  simp only [w629898, v565175 h, fun i => v565175 (h.pderiv (i := i)), mul_eq_zero, pow_eq_zero_iff', c0, false_and, false_or]
def toD {N e : ℕ} (Ψ : w901613.v838904 w687479 N e) (e0 : 0 < e) : E291425.v838904 w687479 N :=
  ⟨Ψ.F, e, e0, Ψ.hom, fun _ h => by_contra fun n => Ψ.w928304 n (funext h)⟩
theorem w048906 {c : w687479} (h : c ≠ 0) {G : w704041 w687479 1} {t} : w629898 (C c * G) t ↔ w629898 G t := by simp [w629898, pderiv_C_mul, h]

end w901613.w546555.U
