import P.M97992

set_option autoImplicit false
namespace w399838.M
open w581521
variable {F : ℕ → ℕ} (g : w265480 F) {D : w063846} {R : ℕ} (s : w224615 D R)
include g s
theorem w653954 (i j) : w123946 (F R) (w825663 D.L ℂ i j) := by
  have := g.v157470 s.1
  have r : (D.n : ℤ) ≤ R := Int.ofNat_le.2 s.2.1.1
  have a : ∀ (f : Fin D.n → ℤ) (b : ℤ), 0 ≤ b → (∀ x, |f x| ≤ b) → |∑ x, f x| ≤ R * b := fun f b p h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => h x).trans (by
      rw [Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right r p))
  refine w060607.w511838 ((a _ _ (by positivity) fun x => a _ (R * R) (by positivity) fun y => (abs_mul _ _).trans_le
    (mul_le_mul (s.2.1.2 ..) (s.2.1.2 ..) (abs_nonneg _) (by positivity))).trans ?_) (by omega)
  exact_mod_cast (show R * (R * (R * R)) = R ^ 4 by ring).trans_le (g.pow R)
theorem w324262 : (w825663 D.L ℤ).det.natAbs ≤ F (F R) := by
  have := g.v157470 s.1
  have := s.2.1.1
  have := ((w399838.K.v783589.w085240 _ _ (g.w433939 (w653954 g s) (by rw [Fintype.card_fin]; omega))).2.2.2.2.2.2 ((w825663 D.L ℤ).det : ℤ)
    (((Int.castRingHom ℂ).map_det (w825663 D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rwa [Rat.num_intCast, ← Int.natCast_natAbs, Nat.cast_le] at this
end w399838.M
