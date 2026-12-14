import P.M62711
import P.M98016
set_option autoImplicit false

theorem w249175.P.w031609 (he : w249175.v931748) : w249175.w435401 := by
  intro ι _ k x fd m
  obtain ⟨N, a, b, c⟩ := w249175.P.w793557.v044035 k (w249175.v122109 x) none rfl (fun o => o.rec k.one_mem m) w249175.ht fun F _ _ => he (Option ι) F
  exact ⟨N, a, b, fun v n u i => c v n u (some i)⟩
