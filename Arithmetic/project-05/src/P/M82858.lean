module
public import P.M60889

@[expose] public section

namespace w439130.w409989

theorem w066134 : w999109 := by
  intro m t hm w907166
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  by_contra hle
  have hsq := w907166 (p - m) (by omega) (by omega)
  rw [show m + (p - m) = p by omega] at hsq
  exact hsq hp.squarefree

end w439130.w409989
