import P.M04381

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606

theorem w123391 (N q d t u j : ℕ) :
    w055593 N q d t u (j + 1) = 4 * (w048044 N q d t u (j + 1) + w844545 N q d t) + 2 + w609865 N q d t u := rfl

theorem w537992 (N q d t u j : ℕ) :
    w048044 N q d t u (j + 2) = w048044 N q d t u (j + 1) + w844545 N q d t + (d - 1) * w055593 N q d t u
            (j + 1) := rfl

theorem w980875 (N q d t u : ℕ) (hd : 1 ≤ d) :
    (w609865 N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (w757562 N q d t * ((2 * w493496 N q d t +
      1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N q d t) + w844545 N q d t * N)) := by
  have he : 0 < w121947 N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have w681963 : (w121947 N q d t : ℝ) ≠ 0 := by positivity
  simp only [w609865]; push_cast; field_simp; ring

theorem w375761 (N q d t u j : ℕ) (h' : ℝ) :
    w345651 N q d t u h' (j + 1) = (d : ℝ) * (w757562 N q d t * ((2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) *
      w121947 N q d t + 2 * w493496 N q d t) + w844545 N q d t * N) + (1 + 1 / (4 * d)) * h' * w048044 N q d t u
          (j + 2) :=
  rfl

theorem w603459 (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem w026373 (N q d t u : ℕ) : (u + 1) * N ≤ w040448 N q d t u := by
  unfold w040448
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem w411001 {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (w528902 : 0 ≤ γ) (w076856 : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (w070485 : 1 ≤ N * (u + 1) * h') (w515419 : 1 / K ≤ h')
    (w767044 : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have w736210 : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have w694113 : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left w528902 w070485
  have w033666 : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have w574061 : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have w727708 : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX w736210
  rw [e1]
  nlinarith [e2, w694113, w033666, w574061, w727708, w515419]

theorem w449849 : w413796 := by
  intro N q d t u h' x J hN hd w513829 hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have w767044 : 0 < h' := by nlinarith
  have w070485 : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ w040448 N q d t u := by exact_mod_cast w026373 N q d t u
  have w344882 : (0 : ℝ) < w040448 N q d t u := by nlinarith
  have w515419 : 1 / (w040448 N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ w344882]; nlinarith [mul_le_mul_of_nonneg_left hK w767044.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ w513829]; exact hx
  have w939143 : (w048044 N q d t u (j + 2) : ℝ) =
      w048044 N q d t u (j + 1) + w844545 N q d t + ((d : ℝ) - 1) * w055593 N q d t u (j + 1) := by
    rw [w537992]; push_cast [Nat.cast_sub hd]; ring
  have w793207 : (w055593 N q d t u (j + 1) : ℝ) =
      4 * ((w048044 N q d t u (j + 1) : ℝ) + w844545 N q d t) + 2 + w609865 N q d t u := by
    rw [w123391]; push_cast; ring
  rw [w980875 N q d t u hd] at w793207
  refine ⟨?_, ?_⟩
  · rw [w375761]
    exact add_nonneg (w603459 _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) w767044.le) (Nat.cast_nonneg _))
  · rw [w375761, w939143]
    exact w411001 hd' (w603459 _ _ _ _ _ _)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (w793207.trans (by ring)) w070485 w515419 w767044 hxJ

end w403962.w560503.w338905
