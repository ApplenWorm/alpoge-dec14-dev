import P.M32657
import P.M33737
set_option autoImplicit false

theorem w803620.w723555.w824676 : w803620.w999701 := by
  intro k K _ _ _ _ _ σ _ _ z D w357546 O h
  have := h.1
  exact (w803620.w723555.v537254 z D w357546.tb w357546.dual O h.2).imp_left fun q a => (q a).imp fun u e => ⟨e.1, by rw [one_mul, pow_one]; exact e.2⟩
