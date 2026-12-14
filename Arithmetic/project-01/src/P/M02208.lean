import P.M48317
import P.M42163
set_option autoImplicit false

theorem w249175.P.fin (hul : w249175.w488032) : w249175.w383877 := by
  intro g I G _ _ e Λ u H ϑ y f
  obtain ⟨c, w379032⟩ := w249175.P.w523590.both f.base.w502884.1 f.base.w502884.2 f.base.w069986 f.base.ker f.base.tor
  refine ⟨fun R hR => ⟨fun K w067778 two => ?_, fun l w702372 => ?_⟩, ?_⟩
  · obtain ⟨U, N, w314287, hU, h⟩ := hul g G e Λ u f.base I H y K ⟨ϑ, f.w589363, f.ne, f.val⟩
    exact w379032 K U N w314287 hU (fun z a m => ⟨fun p => w067778 ((h z a m).1 p), (h z a m).2⟩) two
  · rw [c l w702372.ne']
    exact Nat.cast_le.2 (Nat.pow_le_pow_right w702372 hR)
  · rw [c 2 two_ne_zero, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
