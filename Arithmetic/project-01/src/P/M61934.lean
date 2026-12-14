import P.M42459
import P.M72288
set_option autoImplicit false

theorem w249175.P.w124499 : w249175.w778952 := fun _ _ _ k h i => by
  obtain ⟨e, f, n, T, a, b, c, t, p⟩ := w249175.P.w394300.v044035 k h i
  exact ⟨_, _, n, b, a, c, by simpa only [t] using p⟩
