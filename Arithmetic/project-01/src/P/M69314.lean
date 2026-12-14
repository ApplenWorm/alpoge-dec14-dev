import P.M42459
import P.M96398
set_option autoImplicit false

theorem w249175.P.w774495 : w249175.w370870 := by
  intro K _ A e ε g Ω j hε t
  obtain ⟨M, i, X, π, h1, h2, h3⟩ := w357067.w664428.w954979 t hε
  exact ⟨M, i, X, π, h2, h1, h3⟩
