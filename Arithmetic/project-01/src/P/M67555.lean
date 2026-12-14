import P.M69322
import P.M03585

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem w798317 : v132643 → w654583 → w967217 → ∀ de, w576900 de → w790083 de := by
  intro m0 w894543 w493812 de h hde w641148
  obtain ⟨c, hc, h⟩ := h hde w641148
  obtain ⟨C, -, w894543⟩ := w894543 de hde
  refine ⟨c, hc, fun K _ _ f T hT => h K f T fun x hx => ?_⟩
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.v089970^[n] (w752720 x) ≠ 0 ∧ w573381 f (f.v089970^[n] (w752720 x)) = (de : ℝ) ^ n * w573381 f (w752720 x) := by
    intro n
    induction n with
    | zero => exact ⟨w300491.w937067 x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(w894543 K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (w894543 K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : w573381 f (w752720 x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [w484841, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (w493812 de hde K f ∅).1)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end w018216.v568754
