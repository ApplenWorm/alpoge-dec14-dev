import P.M54950

noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701

theorem w944051 : w323191 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ w439130.w181769.v594492 s := (w439130.w181769.w056155 le_rfl).trans ok.1
  have w326185 : w439130.w181769.v594492 s ≤ s.lam := by
    simpa using ok.w358736 (a := 1) (by have := w.exponent; omega)
  have w308795 : s.lam ≤ s.J := by simpa using ok.w008682 (a := 1) (by have := K.w093699; omega)
  have w513829 : 2 ≤ s.J := by linarith
  have w798810 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < w439130.w181769.v594492 s := by linarith
  refine ⟨⟨?_, by rw [w439130.w181769.v066965]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (w439130.w181769.w293353 (n : ℝ)).trans ok.1, ok.w358736 w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [w439130.w181769.v066965, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end w439130.E.w969710
