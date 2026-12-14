import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w886986 : w287023 := by
  intro key G _ C w351783 r l X w P hP N hN H hH ε hε hs
  have co := w.tov144735
  obtain ⟨τ, hτ, h⟩ := key r
  obtain ⟨u, hu⟩ := exists_nat_ge (2 * τ / ε)
  have hu0 : 0 < u := by exact_mod_cast (show 0 < 2 * τ / ε by positivity).trans_le hu
  rw [div_le_iff₀ hε] at hu
  obtain ⟨c, hc⟩ := w.dom H hH N hN
  obtain ⟨d, hd⟩ := w.dom H hH X w.mem
  have w239445 := co.w215139 (co.sub hH)
  have hl : ∀ A ∈ C, ∀ B ∈ C, ∀ b : ℕ, 0 < b → l A (b • B) = b * l A B := fun A hA B hB b hb => by
    simpa using w.hom A hA B hB 1 b one_pos hb
  have step : ∀ j : ℕ, (∃ n : ℕ, (n + 1) • (u • (P - N) + j • H - H) ∈ w351783) → ∃ n : ℕ, n • (P - N) - H ∈ w351783 := by
    intro j
    induction j with
    | zero => exact fun ⟨n, hn⟩ => ⟨(n + 1) * u, by convert co.w046127 _ hn _ (w239445 n) using 1; module⟩
    | succ j ih =>
      rintro ⟨n, hn⟩
      have m1 := co.v891801 hP hu0
      have w066881 := co.v891801 hH j.succ_pos
      obtain ⟨m, hm, h1⟩ := h G C w351783 l X w _ (co.w947723 _ m1 _ w066881) _ (co.v891801 hN hu0) _ (co.v891801 hH two_pos)
        ((n + 1) * (d + 1)) (by positivity) (by
          convert co.w046127 _ (co.w046127 _ (co.w215139 hn (d + 1)) _ hd) _ (w239445 (n * (d + 1) + 1)) using 1
          rw [Nat.succ_eq_add_one]; module) fun A hA => by
          rw [w.add A hA _ m1 _ w066881, hl A hA P hP u hu0, hl A hA N hN u hu0, hl A hA H hH 2 two_pos]
          have := mul_le_mul_of_nonneg_left (hs A hA) u.cast_nonneg
          have := mul_le_mul_of_nonneg_right hu (w.pos A hA H hH).le
          have := w.pos A hA _ w066881
          push_cast
          linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact ih ⟨m, by convert h1 using 2; rw [Nat.succ_eq_add_one]; module⟩
  exact step (u * c + 1) ⟨0, by convert co.w215139 (co.w046127 _ hc _ (co.sub hP)) u using 1; module⟩

end w439130.w034418.v610620
