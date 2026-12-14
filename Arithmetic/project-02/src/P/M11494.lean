import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w656506 : w052174 := by
  intro w775305 r
  obtain ⟨κ, hκ, h⟩ := w775305 r
  refine ⟨2 * (r + 1) * κ, by positivity, fun G _ C w351783 l X w P hP N hN H hH c hc he hs => ?_⟩
  have co := w.tov144735
  obtain ⟨A, hA, k, hk, h1, h2⟩ := h G C w351783 l X w P hP N hN c hc he
  have h3 := w.hom A hA H hH 1 k one_pos hk
  simp only [one_smul, Nat.cast_one, one_pow, one_mul] at h3
  have h4 : 2 * (r + 1) * (k * l A H) ≤ l A A := le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left (hs A hA) k.cast_nonneg]) hκ
  obtain ⟨n, hn, h5, -⟩ := w.w907786 A hA _ (co.v891801 hH hk) 0 le_rfl (by rw [h3]; linarith [w.pos A hA A hA]) 1
  exact ⟨n * k, by positivity, by convert co.w046127 _ (co.w215139 h1 n) _ h5 using 1; module⟩

end w439130.w034418.v610620
