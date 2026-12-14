module
public import P.M62941

@[expose] public section

namespace w387988.w206840

open w351061 w439130.V.w618655 w533159

private theorem w119735 {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {O U : ℂ}
    (hO : O ∈ w900622 a b c) (hU : U ∈ w900622 a b c) (w535117 : O ≠ U) (z : ℂ) :
    z ∈ w900622 a b c ↔ ((z - O) / (U - O)).im = 0 := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 w535117.symm
  simp only [w900622, Set.mem_ofPred_eq] at hO hU ⊢
  rw [Complex.div_im, ← sub_div, div_eq_zero_iff, or_iff_left (Complex.normSq_pos.2 hd).ne']
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · intro hz
    rcases hab with ha | hb
    · refine mul_left_cancel₀ ha ?_
      linear_combination (z.im - O.im) * (hU - hO) - (U.im - O.im) * (hz - hO)
    · refine mul_left_cancel₀ hb ?_
      linear_combination (U.re - O.re) * (hz - hO) - (z.re - O.re) * (hU - hO)
  · intro h
    have w795422 : U.re - O.re ≠ 0 ∨ U.im - O.im ≠ 0 := by
      by_contra! h'
      exact hd (Complex.ext (by simpa using h'.1) (by simpa using h'.2))
    rcases w795422 with w795422 | w588651
    · refine mul_left_cancel₀ w795422 ?_
      linear_combination (z.re - O.re) * (hU - hO) + b * h + (U.re - O.re) * hO
    · refine mul_left_cancel₀ w588651 ?_
      linear_combination (z.im - O.im) * (hU - hO) - a * h + (U.im - O.im) * hO

private theorem w039769 (O U z w : ℂ) :
    dist ((z - O) / (U - O)) ((w - O) / (U - O)) = dist z w / dist U O := by
  rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq, div_sub_div_same,
    sub_sub_sub_cancel_right, norm_div]

private theorem w340059 {S : Set ℂ} (hS : w209991 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    w209991 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem w235685 {g g' : ℕ} {O U z w : ℂ} (hzw : w024773 g z w)
    (w535117 : w024773 g' O U) :
    w024773 (g * g') ((z - O) / (U - O)) ((w - O) / (U - O)) := by
  obtain ⟨s, hs, hs'⟩ := hzw
  obtain ⟨r, hr, hr'⟩ := w535117
  exact ⟨s / r, hs.v964276 hr, by rw [w039769, hs', dist_comm, hr', Rat.cast_div]⟩

private theorem w373033 {b g' : ℕ} {O U z w : ℂ} (w535117 : O ≠ U)
    (h : w024773 b ((z - O) / (U - O)) ((w - O) / (U - O))) (hr : w024773 g' O U) :
    w024773 (g' * b) z w := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨r, hr, hr'⟩ := hr
  have hr0 : (r : ℝ) ≠ 0 := hr' ▸ dist_ne_zero.2 w535117
  rw [w039769, dist_comm U O, hr'] at hs'
  refine ⟨r * s, hr.mul hs, ?_⟩
  rw [Rat.cast_mul, ← hs', mul_div_cancel₀ _ hr0]

theorem w835130 : w149098 := by
  intro G G' hGG' w329265 g S hS a b c hab u w hu hw w945463 hwu
  rintro z ⟨w055033, w811480⟩ i
  obtain ⟨hinj, w625383, hud⟩ := hu
  have w535117 : u 0 ≠ u 1 := fun h ↦ absurd (hinj h) (by decide)
  have hd : u 1 - u 0 ≠ 0 := sub_ne_zero.2 w535117.symm
  set φ : ℂ → ℂ := fun z ↦ (z - u 0) / (u 1 - u 0) with hφ
  have w946672 : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  have hL := w119735 hab (w625383 0).2 (w625383 1).2 w535117
  have hr : w024773 g (u 0) (u 1) := hud 0 1
  have h0 : φ (u 0) = 0 := by simp [hφ]
  have h1 : φ (u 1) = 1 := div_self hd
  have w192477 (j : Fin 5) (k : Fin 2) : w024773 (g * g) (φ (w j)) (φ (u k)) :=
    w235685 (hwu _ ⟨j, rfl⟩ k) hr
  have key := w329265 (g * g) (φ '' S)
    (w340059 hS (w625383 0).1 (w625383 1).1) ⟨u 0, (w625383 0).1, h0⟩
    ⟨u 1, (w625383 1).1, h1⟩ (φ ∘ w) (w946672.comp hw)
    (fun j ↦ ⟨⟨w j, (w945463 j).1, rfl⟩, fun h ↦ (w945463 j).2 ((hL _).2 h), h0 ▸ w192477 j 0, h1 ▸ w192477 j 1⟩)
    (φ z) ⟨z, w055033, rfl⟩ ((hL z).1 w811480)
  have hb : g * G (g * g) ≤ G' g := by
    have h := hGG'.1
    refine hGG'.le (i := 3) ?_ (by norm_num)
    exact h.v904578 (h.w016201 2 g)
      (h.v073861 (h.up (h.v904578 (h.w016201 0 g) (h.w016201 0 g)) (by norm_num)))
  fin_cases i
  · exact (w373033 w535117 (h0 ▸ key.1 : w024773 _ (φ z) (φ (u 0))) hr).mono hb
  · exact (w373033 w535117 (h1 ▸ key.2 : w024773 _ (φ z) (φ (u 1))) hr).mono hb

end w387988.w206840
