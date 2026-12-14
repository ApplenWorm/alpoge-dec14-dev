import P.M35724

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w439130.E

theorem w051543 (w018676 : w161026) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → v936915) (z : σ → ℝ) (π ε : ℝ) (hs : v405171 top bot) (w512847 : w931289 Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    w931289 (v987712 (w628006 top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      w931289 (v987712 (w628006 top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [w565735 top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact w512847
    · intro b s hb ih
      rw [w287500 top bot hs c Z hb, Finset.sum_insert hb]
      have h := w018676 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [w504929, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ

theorem w188490 : w041298 := by
  intro w763812 A d n K hK σ _ _ B _ top bot c Z z hs hcard w512847 w740289
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w018676, w975856⟩ := w763812.var
  have he : 0 < Real.exp (-K.w922789) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.w922789) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.w922789) * Real.exp (-K.w922789 - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.w922789 - z (top β)) = Real.exp (-K.w922789) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.w922789) * Real.exp (-K.w922789 - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.w922789 - z (top β))) := by gcongr; exact w740289 β
      _ = 2 * Real.exp (-K.w922789) := by rw [e2]
  obtain ⟨g, hg⟩ := w975856 Z _ z 0 _ w512847 (w051543 w018676 top bot c Z z 0 _ hs w512847 hc)
  refine ⟨g, ?_⟩
  unfold w932892 at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have w715732 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.w189020 (by norm_num)
  rw [pow_one] at w715732
  have hp := hK.w987722.2.1
  have hQ := hK.w955518
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.w922789)) ≤ K.Q * (2 * Real.exp (-K.w922789)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right w715732 he.le]

end w439130.E.w816080
