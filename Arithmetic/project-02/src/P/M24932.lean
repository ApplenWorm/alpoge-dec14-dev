import Mathlib

open Complex Filter Topology Set

namespace w439130.w705092.w823593.w001489

def w436089 (u : ℂ) : Prop := 0 < u.re ∨ (u.re = 0 ∧ 0 < u.im)

private def w833251 (ψ : ℝ) : Prop := 0 < Real.cos ψ ∨ (Real.cos ψ = 0 ∧ 0 < Real.sin ψ)

theorem w510478 {u : ℂ} (hu : u ≠ 0) : w436089 (-u) ↔ ¬w436089 u := by
  unfold w436089
  simp only [neg_re, neg_im, neg_pos, neg_eq_zero]
  constructor
  · rintro (h | ⟨h0, h⟩) (h' | ⟨w918091, h'⟩) <;> linarith
  · intro h
    rcases lt_trichotomy u.re 0 with hr | hr | hr
    · exact Or.inl hr
    · refine Or.inr ⟨hr, ?_⟩
      rcases lt_trichotomy u.im 0 with hi | hi | hi
      · exact hi
      · exact absurd (Complex.ext hr hi) hu
      · exact absurd (Or.inr ⟨hr, hi⟩) h
    · exact absurd (Or.inl hr) h

private theorem w707023 {v : ℂ} (w573381 : v ≠ 0) (t : ℝ) :
    w436089 (exp (t * I) * v) ↔ w833251 (t + arg v) := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 w573381
  have he : exp (t * I) * v = (‖v‖ : ℂ) * exp (((t + arg v : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [he]
  unfold w436089 w833251
  simp only [re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    mul_pos_iff_of_pos_left hr, mul_eq_zero, hr.ne', false_or]

private theorem w963820 (ψ : ℝ) (n : ℤ) :
    w833251 (ψ - n * (2 * Real.pi)) ↔ w833251 ψ := by
  simp only [w833251, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

private theorem w684417 {ψ : ℝ} (h1 : -(Real.pi / 2) < ψ) (h2 : ψ ≤ Real.pi + Real.pi / 2) :
    w833251 ψ ↔ ψ ≤ Real.pi / 2 := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rcases h2.lt_or_eq with h2 | h2
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt hlt h2
      rcases h with h | ⟨h, _⟩ <;> linarith
    · subst h2
      have hc : Real.cos (Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two]; simp
      have hs : Real.sin (Real.pi + Real.pi / 2) = -1 := by
        rw [Real.sin_add_pi_div_two]; simp
      rcases h with h | ⟨_, h⟩ <;> linarith
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.cos_pos_of_mem_Ioo ⟨h1, h⟩)
    · subst h
      exact Or.inr ⟨Real.cos_pi_div_two, by rw [Real.sin_pi_div_two]; exact one_pos⟩

private theorem w001972 (ψ : ℝ) :
    ∃ n : ℤ, -(Real.pi / 2) < ψ - n * (2 * Real.pi) ∧ ψ - n * (2 * Real.pi) ≤ Real.pi + Real.pi / 2 := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-(Real.pi / 2)) ψ
  rw [← self_sub_toIocDiv_mul] at h
  exact ⟨_, h.1, by linarith [h.2]⟩

theorem w322601 {v : ℂ} (w573381 : v ≠ 0) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hca : c ≤ a + Real.pi) (ha : w436089 (exp (a * I) * v)) (hb : ¬w436089 (exp (b * I) * v)) :
    ¬w436089 (exp (c * I) * v) := by
  rw [w707023 w573381] at ha hb ⊢
  obtain ⟨n, h1, h2⟩ := w001972 (a + arg v)
  have ha' := (w963820 (a + arg v) n).2 ha
  rw [w684417 h1 h2] at ha'
  have hb' : ¬w833251 (b + arg v - n * (2 * Real.pi)) := fun h =>
    hb ((w963820 (b + arg v) n).1 h)
  rw [w684417 (ψ := b + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hb'
  intro hc
  have hc' := (w963820 (c + arg v) n).2 hc
  rw [w684417 (ψ := c + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hc'
  exact hb' (by linarith)

theorem w775018 (v : ℂ) (a : ℝ) :
    ∀ᶠ b : ℝ in 𝓝[≤] a, (w436089 (exp (b * I) * v) ↔ w436089 (exp (a * I) * v)) := by
  rcases eq_or_ne v 0 with rfl | w573381
  · exact Eventually.of_forall fun _ => by simp only [mul_zero]
  obtain ⟨n, h1, h2⟩ := w001972 (a + arg v)
  have w137697 : ∀ ε : ℝ, 0 < ε → ε ≤ a + arg v - n * (2 * Real.pi) + Real.pi / 2 →
      (Real.pi / 2 < a + arg v - n * (2 * Real.pi) → ε ≤ a + arg v - n * (2 * Real.pi) - Real.pi / 2) →
      ∀ᶠ b : ℝ in 𝓝[≤] a, (w436089 (exp (b * I) * v) ↔ w436089 (exp (a * I) * v)) := by
    intro ε hε w316566 hε2
    filter_upwards [Ioc_mem_nhdsLE (show a - ε < a by linarith)] with b hb
    rw [w707023 w573381, w707023 w573381, ← w963820 (b + arg v) n,
      ← w963820 (a + arg v) n, w684417 h1 h2,
      w684417 (ψ := b + arg v - n * (2 * Real.pi)) (by linarith [hb.1]) (by linarith [hb.2])]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      linarith [hε2 h', hb.1]
    · intro h
      linarith [hb.2]
  by_cases hψ : a + arg v - n * (2 * Real.pi) ≤ Real.pi / 2
  · exact w137697 _ (by linarith) le_rfl (fun h => absurd hψ (not_le.2 h))
  · push Not at hψ
    exact w137697 _ (by linarith) (by linarith [Real.pi_pos]) (fun _ => le_rfl)

end w439130.w705092.w823593.w001489
