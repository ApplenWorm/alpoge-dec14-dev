import P.M00897
import P.M65082
set_option autoImplicit false
open w258468.W Fintype in
theorem w258468.w069090.V.w467944 (pow : w803620.w896348) : w258468.V.w177101 := by
  refine ⟨fun s => (s + 1) ^ (s + 2), fun s => w488775.mono (j := 4) (.pow (.v639272 .v570375) (.v639272 .v570375)), ?_⟩
  rintro s k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w357546 ge - ⟨c, -, h⟩
  obtain ⟨a, b⟩ := w258468.w069090.V.w155224 pow w442252 w357546.fg tb w357546.tb ge h
  rw [card_sum] at c
  refine ⟨⟨by omega, w357546.tb, a⟩, fun I _ _ hI A _ L _ _ _ _ ι w857491 => ?_⟩
  have l : s + s * s ≤ (s + 1) ^ (s + 2) := le_trans (by nlinarith) (Nat.pow_le_pow_right s.succ_pos (Nat.le_add_left 2 s))
  refine ⟨le_trans ?_ l, (b I A L ι w857491).1, (b I A L ι w857491).2.mono ((Nat.pow_le_pow_left s.le_succ _).trans (Nat.pow_le_pow_right s.succ_pos (by omega)))
    (((Nat.mul_le_mul_left s hI).trans (Nat.le_add_left _ _)).trans l)⟩
  rw [card_sum, card_prod]
  exact add_le_add ((Fintype.card_le_of_injective _ Subtype.val_injective).trans (by omega)) (Nat.mul_le_mul hI (by omega))
