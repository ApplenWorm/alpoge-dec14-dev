import P.M04381

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606

theorem w961692 {N q d t : ℕ} {S E w075134 w937499 x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (w513829 : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * w493496 N q d t * w121947 N q d t + w493496 N q d t) - w852908 N q t * S - d * N * w786239 N
        q - d) * J ≤ w075134)
    (hu : w852908 N q t * E - w852908 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * w786239 N q * J ≤ w937499)
    (hx : w075134 + w937499 ≤ x) :
    ((d : ℝ) * (2 * w493496 N q d t * w121947 N q d t + w493496 N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (w852908 N q t : ℝ) = 16 * N * w786239 N q * ((t : ℝ) + 1) := by
    simp only [w852908]; push_cast; ring
  have w874173 : (1 : ℝ) ≤ w786239 N q := by
    have : 0 < w786239 N q := by unfold w786239; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (w852908 N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ w852908 N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (w852908 N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * w786239 N q * d * J := by
    rw [hl]; field_simp
  have h3 : (w852908 N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * w786239 N q * d * J := by
    rw [hl]; field_simp; ring
  have w679712 : (2 : ℝ) ≤ N * w786239 N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * w786239 N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right w679712 (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem w775917 : w380202 := by
  intro N q d t u S E w075134 w937499 x J hN hd w513829 hvol hψ hu hx
  have w036682 := w961692 hN hd w513829 hvol hψ hu hx
  have hT : (1 : ℝ) ≤ w757562 N q d t := by
    have : 0 < w757562 N q d t := by unfold w757562; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ w040448 N q d t u := by
    have : 0 < w040448 N q d t u := by unfold w040448; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * w493496 N q d t * w121947 N q d t + w493496 N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ w513829]; exact w036682
  have w578897 : 1 / (w040448 N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ w757562 N q d t)
  refine ⟨by simp only [w345651]; positivity, ?_⟩
  simp only [w345651, w055593]
  nlinarith [hm, w578897, hT]

end w403962.w560503.w338905
