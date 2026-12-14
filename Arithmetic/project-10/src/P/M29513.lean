module
public import P.M40494

@[expose] public section

namespace w387988.w304991

private lemma w470165 {X : ℝ} (hX : 1 ≤ X) {a : ℝ} (ha : a ≤ 5 / 6)
    (ε : ℝ) : X ^ (a + ε) ≤ X ^ ((5 : ℝ) / 6 + ε) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

private lemma w447395 {X : ℝ} (hX : 0 < X) (ε : ℝ) :
    X ^ (1 + ε) * X ^ (-(1 : ℝ) / 6) = X ^ ((5 : ℝ) / 6 + ε) := by
  rw [← Real.rpow_add hX]
  ring_nf

theorem w320569 : w695611 := by
  intro C w712974 hAx w460165 n X hX S hS
  classical
  have w640087 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  let w609215 : ℤ × ℤ → Prop := fun q => q.1 = 0 ∨ q.2 = 0
  let low : ℤ × ℤ → Prop := fun q => (w326043 q.1 q.2 : ℝ) ≤ X
  let R := S.filter fun q => ¬ w609215 q
  have hcard : (S.card : ℝ) =
      (S.filter w609215).card + (R.filter low).card + (R.filter fun q => ¬ low q).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) w609215,
      ← Finset.card_filter_add_card_filter_not (s := R) low]
    push_cast
    ring
  have h₁ : ((S.filter w609215).card : ℝ) ≤
      w096023 n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hAx n X hX _ fun q hq => ?_).trans ?_
    · obtain ⟨w569101, hq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr, hd, hc⟩ := hS q w569101
      exact ⟨hr, hq, hd, hc⟩
    · exact mul_le_mul_of_nonneg_left
        (w470165 hX (by norm_num) _) (Nat.cast_nonneg _)
  have h₂ : ((R.filter low).card : ℝ) ≤ 9 * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (w460165 X hX _ fun q hq => (Finset.mem_filter.mp hq).2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by norm_num)
  have h₃ : ((R.filter fun q => ¬ low q).card : ℝ) ≤
      C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (w712974 n X X hX hX _ fun q hq => ?_).trans_eq ?_
    · obtain ⟨w255358, hh⟩ := Finset.mem_filter.mp hq
      obtain ⟨w569101, hq⟩ := Finset.mem_filter.mp w255358
      obtain ⟨hr, hd, hc⟩ := hS q w569101
      simp only [w609215, not_or] at hq
      exact ⟨hr, hq.1, hq.2, hd, hc, (not_le.mp hh).le⟩
    · rw [mul_assoc, w447395 w640087]
  rw [hcard]
  push_cast [w768112]
  linarith

end w387988.w304991
