import Mathlib
set_option autoImplicit false

noncomputable section
namespace w675311.w776185.w781470
open Matrix Filter Topology
variable {n N : ℕ} {p p' : (Fin n → ℂ) → Fin N → ℂ} {y : Fin n → ℂ}
theorem v015178 {m : ℕ} {w : Fin m → Fin N → ℂ} (h : LinearIndependent ℂ w) : ∃ S : Fin m → Fin N, (of fun i j => w i (S j)).det ≠ 0 := by
  by_contra! z
  have t : Submodule.span ℂ (Set.range (of w).col) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := of w) h, Module.finrank_pi])
  have e : (detRowAlternating (n := Fin m) (R := ℂ)).toMultilinearMap = 0 := MultilinearMap.ext_of_span_eq_top (fun _ => t) fun S => (det_transpose _).trans (z S)
  exact one_ne_zero ((det_one (n := Fin m) (R := ℂ)).symm.trans (congrArg (fun f => f (1 : Matrix (Fin m) (Fin m) ℂ)) e))
def v099498 (p : (Fin n → ℂ) → Fin N → ℂ) (y : Fin n → ℂ) : Matrix (Fin (n + 1)) (Fin N) ℂ := of (Fin.cons (p y) fun j => fderiv ℂ p y (Pi.single j 1))
def w544947 (p : (Fin n → ℂ) → Fin N → ℂ) (S : Fin (n + 1) → Fin N) (y : Fin n → ℂ) : ℂ := ((v099498 p y).submatrix id S).det
theorem row (a : ℂ) (u : Fin n → ℂ) : Fin.cons a u ᵥ* v099498 p y = a • p y + fderiv ℂ p y u := by
  conv_rhs => rw [pi_eq_sum_univ' u, map_sum]
  simp only [map_smul]
  funext l
  simp [vecMul, dotProduct, v099498, Fin.sum_univ_succ, Finset.sum_apply]
theorem mul (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (S : Fin (n + 1) → Fin N) : (of fun i j => (B i ᵥ* v099498 p y) (S j)).det = B.det * w544947 p S y := by
  rw [w544947, ← det_mul]
  rfl
theorem w326740 {y' : Fin n → ℂ} (B B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (S : Fin (n + 1) → Fin N) (h : ∀ i, B' i ᵥ* v099498 p' y' = B i ᵥ* v099498 p y) :
    B'.det * w544947 p' S y' = B.det * w544947 p S y := by
  rw [← mul, ← mul]
  simp only [h]
theorem w881442 (a : ℂ) (v : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : (of (Fin.cons (Fin.cons a 0) fun j => Fin.cons (v j) (M j)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det = a * M.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by simp, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, of_apply, Fin.cons_zero, Fin.succAbove_zero]
  rfl
theorem w464246 (h : AnalyticAt ℂ p y) (S : Fin (n + 1) → Fin N) : AnalyticAt ℂ (w544947 p S) y := by
  have e : ∀ i l, AnalyticAt ℂ (fun z => v099498 p z i l) y := fun i l => by
    cases i using Fin.cases with
    | zero => exact analyticAt_pi_iff.1 h l
    | succ j => exact analyticAt_pi_iff.1 (((ContinuousLinearMap.apply ℂ (Fin N → ℂ) (Pi.single j 1)).analyticAt _).comp h.fderiv) l
  unfold w544947
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => e _ _)
theorem w683317 {τ : (Fin n → ℂ) → Fin n → ℂ} {s : (Fin n → ℂ) → ℂ} (h : DifferentiableAt ℂ p y) (h' : DifferentiableAt ℂ p' (τ y)) (t : DifferentiableAt ℂ τ y) (d : DifferentiableAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) (S : Fin (n + 1) → Fin N) : (of fun i j => fderiv ℝ τ y (Pi.single j 1) i).det * w544947 p' S (τ y) = s y ^ (n + 1) * w544947 p S y := by
  have q := (h'.hasFDerivAt.comp y t.hasFDerivAt).unique ((d.hasFDerivAt.smul h.hasFDerivAt).congr_of_eventuallyEq e)
  have a := w881442 1 0 (of fun j => fderiv ℂ τ y (Pi.single j 1))
  have b := w881442 (s y) (fun j => fderiv ℂ s y (Pi.single j 1)) (s y • 1)
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_succ'] at b
  rw [one_mul] at a
  rw [t.fderiv_restrictScalars ℝ, ← det_transpose, ← b]
  refine (congrArg (· * _) a.symm).trans (w326740 _ _ S fun i => ?_)
  cases i using Fin.cases with
  | zero => exact (row 1 0).trans (by rw [map_zero, one_smul, e.self_of_nhds]; exact ((row (s y) 0).trans (by rw [map_zero])).symm)
  | succ i =>
    have u : (s y • (1 : Matrix (Fin n) (Fin n) ℂ)) i = s y • Pi.single i 1 := funext fun l => by simp [one_apply, Pi.single_apply, eq_comm]
    refine (row 0 _).trans (Eq.trans ?_ (row _ _).symm)
    rw [zero_smul, zero_add, u, map_smul, add_comm]
    exact congrArg (· (Pi.single i 1)) q
open MvPolynomial in
theorem v563462 {ι : Type} {P : MvPolynomial ι ℂ} {d : ℕ} (h : P.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) : eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s m => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support m]
  ring
end w675311.w776185.w781470
