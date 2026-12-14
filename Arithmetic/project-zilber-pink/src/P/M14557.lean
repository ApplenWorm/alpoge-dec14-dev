import P.M68241
import P.M26085
import P.M45529

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open Matrix Filter Topology w581521.w964983.P
open w581521.w964983 (v930430 w731612 v276258 v376252)
open w581521.v783488 (w122178)
variable {D : w063846} {u u' g : w295602 D.n ℝ → ℂ} {k : ℕ} {y : w295602 D.n ℝ} {γ δ : w473129 D.n}

theorem w899827 (c : w122178 D) (h : D.w750543 u) : AnalyticOnNhd ℂ (fun v => u (c.pt v)) c.Ω := fun v w573381 =>
  w964983.Y.w766587 h ((c.op.1.eventually_mem w573381).mono fun w m => (c.bij.1 w m).1)
    ((v783488.w690583.v957874 c.B.mulVecLin v).congr ((c.op.1.eventually_mem w573381).mono fun w m => (v783488.w309628.w929001 c m).symm))
theorem w979629 (c : w122178 D) (h : D.w750543 u) (h' : D.w750543 u') (hg : D.w750543 g) (e : ∀ y ∈ D.X, u y * g y = u' y * g y)
    (n : ∃ y ∈ D.X, g y ≠ 0) : ∀ y ∈ D.X, u y = u' y := fun y hy => by
  obtain ⟨x, hx, n⟩ := n
  obtain ⟨m, p, -⟩ := c.bij.2 x hx
  have := (w899827 c h).eqOn_of_preconnected_of_eventuallyEq (w899827 c h') c.op.2.1.isPreconnected m
    ((((w899827 c hg _ m).continuousAt.eventually_ne (by rwa [p])).and (c.op.1.eventually_mem m)).mono fun w a =>
      mul_right_cancel₀ a.1 (e _ (c.bij.1 w a.2).1)) (c.bij.2 y hy).1
  simpa only [(c.bij.2 y hy).2.1] using this
variable (cn : w731612)
include cn
theorem w991196 (c : w122178 D) (a : w323984 D.L D.y₀ γ) (h : D.w750543 u) : D.w750543 (v276258 D γ k u) :=
  w065635 (f := fun y => u (v089970 γ y)) ((w733708 c).2 ((((w733708 c).1 h).comp (c.w499379 γ a).differentiableOn fun v m =>
    (c.bij.2 _ (w893910 a (c.bij.1 v m).1)).1).congr fun v m => congrArg u (c.bij.2 _ (w893910 a (c.bij.1 v m).1)).2.1.symm))
      (w006277 cn _).1 (fun _ hy => (w733844 cn a hy).1) k
theorem w026549 (a : w323984 D.L D.y₀ γ) (hy : y ∈ D.X) : v276258 D δ k u (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * v276258 D (δ * γ) k u y := by
  rw [v276258, v276258, w963817, w099627, (w733844 cn a hy).2.1, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (w733844 cn a hy).1)]
theorem v219263 (a : w323984 D.L D.y₀ γ) (b : w323984 D.L D.y₀ δ) (l : ∀ y ∈ D.X, u (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * u y) (hy : y ∈ D.X) :
    v276258 D (γ * δ) k u y = v276258 D δ k u y := by
  rw [v276258, v276258, w963817, w099627, (w733844 cn b hy).2.1, mul_pow, l _ (w893910 b hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (w733844 cn a (w893910 b hy)).1)]
theorem w603047 (a : w323984 D.L D.y₀ γ) (hy : y ∈ D.X) : v276258 D γ k u y = u y ↔ u (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * u y := by
  rw [v276258, div_eq_iff (pow_ne_zero _ (w733844 cn a hy).1), mul_comm]
theorem w215642 : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ γ, w323984 D.L D.y₀ γ → ∀ y ∈ D.X, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.w825404 (v930430 D γ) y‖ := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h _ w350410).2.2.2.2
  refine ⟨C, c, C0, fun γ a y hy => ?_⟩
  obtain ⟨-, w838305, -, w862646, -⟩ := h y hy
  have w744651 : 0 ≤ C * (1 + ‖y‖) ^ c := by positivity
  have T1 := w862646.trans (mul_le_of_le_one_right w744651 w838305)
  rw [← (w733844 cn a hy).2.2] at w862646
  have w023185 := w862646.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (h _ (w893910 a hy)).2.1) w744651)
  refine (one_le_sq_iff₀ (by positivity)).1 (w023185.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ T1 two_ne_zero) (sq_nonneg _)

end w581521.w926680.w682902
