import P.M78841
import P.M46729
import P.M44315
import P.M27680
import P.M17739

namespace w439130.w276051.w862420

open w439130.V.w618655

def w047045 (g d : ℕ) : ℕ := w126701^[15] (w126701^[8] (w347205 E.w858269 w949398)) (g + d)

theorem w298563 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    w439130.w250134.w702303 g d (w047045 g d : ℕ) :=
  w439130.w250134.w593574 w439130.w250134.w618655.w166834.w395376 hg d

theorem w883899 : Computable₂ w047045 :=
  (w439130.w250134.w329724 (w439130.w250134.w329724 w439130.w250134.w618655.w297295 8) 15).comp
    Primrec.nat_add.to_comp

theorem w405540 :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → w439130.w250134.w702303 g d (A g d) :=
  ⟨w047045, w883899, fun _ d hg => w298563 hg d⟩

theorem w683496 : w439130.w250134.w959333 :=
  w439130.w250134.w326786 w439130.w250134.w618655.w415752

theorem w250956 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : w439130.w250134.w702303 g d (ack 28 (g + d + 5) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ hp hf hgen S hS
  obtain ⟨z, G, h₁, h₂, h₃, h₄, h₅⟩ := w298563 hg d F hd K L hp hf hgen S hS
  refine ⟨z, G, h₁, h₂, h₃, h₄, h₅.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (w439130.w250134.w618655.w680316 (g + d))) ?_)⟩
  have h₆ : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  exact add_nonneg (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _))) (Real.log_nonneg h₆)

end w439130.w276051.w862420
