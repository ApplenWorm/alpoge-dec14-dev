import P.M18148
import P.M08631
set_option autoImplicit false

namespace w675311
open NumberField w812874

theorem w683283 : v119115 → w099156 := by
  intro _ r
  refine ⟨4 ^ r + 4 + r * (4 * 2 ^ r) ^ r + r, fun K _ _ hr D w109557 => ?_⟩
  generalize hc : 4 ^ r + 4 + r * (4 * 2 ^ r) ^ r + r = c
  have d := v560712 K
  have q : 0 < 4 ^ r := by positivity
  have h1 := up (a := 4 ^ r) (b := r) (c := c) d (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg_left (up (a := 4) (b := 1) (c := c) d (by omega) (by omega)) (Nat.cast_nonneg D)
  have h3 := mul_le_mul_of_nonneg_left (up (a := r * (4 * 2 ^ r) ^ r) (b := r) (c := c) d (by omega) (by omega)) (Nat.cast_nonneg D)
  push_cast at h1 h2 h3
  refine ⟨fun I hI => ?_, fun y => ?_⟩
  · obtain ⟨x, t, a, b, e, f, g⟩ := small K I w109557 hI
    rw [hr, mul_pow] at e
    exact ⟨x, t, a, b, e.trans h1, ⟨x.isIntegral_coe, fun ι => (f ι).trans (by linarith)⟩, g⟩
  · obtain ⟨z, h⟩ := v163401 K w109557 y
    rw [hr, mul_pow] at h
    exact ⟨z, RingOfIntegers.isIntegral_coe _, fun ι => (h ι).trans (by linarith)⟩

end w675311
