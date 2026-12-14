import P.M88753
import P.M35441

set_option autoImplicit false

noncomputable section
namespace w228282.B
open Matrix Complex w810138

variable {g : ℕ}

def v452230 (y : w613553 g → ℝ) : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
def v799816 (y : w613553 g → ℝ) : Fin g → ℂ := fun j => (y (.inr j) : ℂ)
def v722287 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)
def w391663 (τ : w300491 g) (y : w613553 g → ℝ) : Fin g → ℂ := v452230 y - τ *ᵥ v799816 y
def w741193 (τ : w300491 g) (x : w613553 g → ℝ) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((v722287 n - v799816 x) ⬝ᵥ τ *ᵥ (v722287 n - v799816 x) / 2 + (v722287 n - v799816 x) ⬝ᵥ (v452230 x + z) + v799816 x ⬝ᵥ v452230 x / 2)
def w326395 (τ : w300491 g) (x : w613553 g → ℝ) (z : Fin g → ℂ) : ℂ := ∑' n, w741193 τ x z n

theorem w958366 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl
theorem w714227 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem w158689 (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩
theorem w287139 : ex 0 = 1 := by simp [ex]
theorem w023310 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by simp [ex, norm_exp]
theorem w845024 (a : ℝ) : ‖ex a‖ = 1 := by simp [w023310]

theorem w283842 (x y : w613553 g → ℝ) : v452230 (x + y) = v452230 x + v452230 y := funext fun j => by simp [v452230]
theorem w552907 (x y : w613553 g → ℝ) : v799816 (x + y) = v799816 x + v799816 y := funext fun j => by simp [v799816]
theorem w814124 (t : ℝ) (y : w613553 g → ℝ) : v452230 (t • y) = (t : ℂ) • v452230 y := funext fun j => by simp [v452230]
theorem w533623 (t : ℝ) (y : w613553 g → ℝ) : v799816 (t • y) = (t : ℂ) • v799816 y := funext fun j => by simp [v799816]
theorem w707734 (τ : w300491 g) (x y : w613553 g → ℝ) : w391663 τ (x + y) = w391663 τ x + w391663 τ y := by
  rw [w391663, w391663, w391663, w283842, w552907, mulVec_add]; abel
theorem w308133 (τ : w300491 g) (t : ℝ) (y : w613553 g → ℝ) : w391663 τ (t • y) = (t : ℂ) • w391663 τ y := by
  rw [w391663, w391663, w814124, w533623, mulVec_smul, smul_sub]

theorem w846634 (x y : w613553 g → ℝ) : ((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) = -(v452230 x ⬝ᵥ v799816 y) + v799816 x ⬝ᵥ v452230 y := by
  simp [J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, v452230, v799816]

theorem w410411 (τ : w300491 g) (y : w613553 g → ℝ) : w309952 τ y = w326395 τ y 0 := by
  refine tsum_congr fun n => ?_
  show ex ((v722287 n + -v799816 y) ⬝ᵥ τ *ᵥ (v722287 n + -v799816 y) / 2 + (v722287 n + -v799816 y) ⬝ᵥ v452230 y - (-v799816 y) ⬝ᵥ v452230 y / 2) = _
  rw [w741193, ← sub_eq_add_neg, add_zero, neg_dotProduct]
  congr 1; ring

theorem w814843 (τ : w300491 g) (y : w613553 g → ℝ) : w309952 τ y = w994896.w864701 τ fun i => (y i : ℂ) := by
  rw [w410411]
  refine tsum_congr fun n => ?_
  rw [w741193, add_zero]; rfl

theorem v255247 {τ : w300491 g} (hτ : τ.IsSymm) (x y : w613553 g → ℝ) :
    v269580 τ x y = ex (-(v799816 y ⬝ᵥ w391663 τ y) / 2) * w326395 τ x (w391663 τ y) := by
  rw [v269580, w410411, w326395, w326395, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [w741193, w741193, ← w958366, ← w958366, w846634, w283842, w552907, w391663, ← sub_sub]
  generalize v722287 n - v799816 x = u
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub, add_zero]
  linear_combination (1 / 2 : ℂ) * w994896.w777306 hτ u (v799816 y) + (1 / 2 : ℂ) * dotProduct_comm (v452230 x) (v799816 y)

theorem w961206 (τ : w300491 g) (x y : w613553 g → ℝ) : ‖v269580 τ x y‖ = ‖w309952 τ (x + y)‖ := by
  rw [v269580, norm_mul, w023310]; simp

theorem w113290 (τ : w300491 g) (y : w613553 g → ℝ) : (fun j => (w391663 τ y j).im) = -(τ.map im *ᵥ fun j => y (.inr j)) := by
  ext j; simp [w391663, v452230, v799816, mulVec, dotProduct, im_sum]

theorem w492695 (τ : w300491 g) (y : w613553 g → ℝ) :
    (fun j => (w391663 τ y j).re) = (fun j => y (.inl j)) - τ.map re *ᵥ fun j => y (.inr j) := by
  ext j; simp [w391663, v452230, v799816, mulVec, dotProduct, re_sum]

theorem w129677 {τ : w300491 g} (hτ : τ ∈ w499241 g) {y : w613553 g → ℝ} (h : w391663 τ y = 0) : y = 0 := by
  have h1 := w113290 τ y
  have h2 := w492695 τ y
  rw [h] at h1 h2
  have h3 : (fun j => y (.inr j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hτ.2.det_pos.ne' (neg_eq_zero.1 (h1.symm.trans (funext fun _ => rfl)))
  rw [h3, mulVec_zero, sub_zero] at h2
  ext (j | j)
  exacts [(congrFun h2 j).symm, congrFun h3 j]

theorem w070628 {τ : w300491 g} (hτ : τ ∈ w499241 g) {y y' : w613553 g → ℝ} (h : w391663 τ y = w391663 τ y') : y = y' := by
  refine sub_eq_zero.1 (w129677 hτ ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y', w707734, w308133, h]; simp

theorem w765152 {τ : w300491 g} (hτ : τ ∈ w499241 g) (z : Fin g → ℂ) : ∃ y, w391663 τ y = z := by
  let w : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun j => (z j).im)
  refine ⟨Sum.elim ((fun j => (z j).re) + τ.map re *ᵥ w) w, funext fun j => Complex.ext ?_ ?_⟩
  · exact (congrFun (w492695 τ _) j).trans (add_sub_cancel_right _ _)
  · refine (congrFun (w113290 τ _) j).trans ?_
    show (-(τ.map im *ᵥ w)) j = _
    rw [mulVec_neg, neg_neg, mulVec_mulVec, mul_nonsing_inv _ hτ.2.det_pos.ne'.isUnit, one_mulVec]

end w228282.B
