import Mathlib
import P.M16618
set_option autoImplicit false

namespace w230523
open Matrix Complex

private lemma w232222 (a b : ℝ) : w221971 (a + b) = w221971 a * w221971 b := by
  simp only [w221971, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma w593177 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    v407895 E (x + y) z = v407895 E x z + v407895 E y z := by
  simp [v407895, add_dotProduct]

private lemma w894169 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    v407895 E x (y + z) = v407895 E x y + v407895 E x z := by
  simp [v407895, mulVec_add, dotProduct_add]

private lemma w226567 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => v407895 E y p := by
  unfold v407895
  fun_prop

private lemma w416992 : Continuous w221971 := by
  unfold w221971
  fun_prop

private lemma w883849 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : w062698 E y (w062698 E z f) = w221971 (v407895 E z y / 2) • w062698 E (y + z) f := by
  funext p
  simp only [w062698, Pi.smul_apply, smul_eq_mul, w894169, w593177]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← w232222, ← w232222]
  congr 2
  ring

private lemma w338386 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : w750543 E J f) : w750543 E J (w062698 E y f) where
  cont := by
    have h1 := (w416992.comp ((w226567 E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  w536605 q w := by
    rw [w883849]
    have h := (hf.w536605 (q + y) w).const_mul (w221971 (v407895 E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma w854739 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, w750543 E J (f i)) : w750543 E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  w536605 q w := by
    have h : (fun t : ℂ => w062698 E q (fun p => ∑ i, ξ i * f i p) (v015092 J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * w142498 E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (w062698 E q (f i) (v015092 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * w142498 E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [w062698, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).w536605 q w).const_mul _

theorem w039942 : v191352 := by
  intro ι _ _ E J
  exact ⟨w883849 E, fun y f hf => w338386 E J y f hf, fun r ξ f hf => w854739 E J r ξ f hf⟩

end w230523
