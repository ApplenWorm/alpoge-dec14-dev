module
public import P.M93280
public import P.M75014

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989

theorem w238002 {K : ℕ → ℕ} (hK : w320756 K) (h₁ : w752572)
    (h₂ : w168232) (h₃ : w771197) (h : w828517) :
    w670901 (w875030 K) := by
  intro j x hx
  have hK' : w481361 (1 / (5 * ((j : ℝ) + 1))) (K (5 * j + 4)) := by
    have h' := hK (5 * j + 4)
    have he : (1 : ℝ) / (((5 * j + 4 : ℕ) : ℝ) + 1) = 1 / (5 * ((j : ℝ) + 1)) := by
      push_cast
      ring
    rwa [he] at h'
  exact h h₁ h₂ h₃ j (K (5 * j + 4)) x hK' hx

theorem w550047 {K : ℕ → ℕ} (hK : w320756 K)
    (h : w030134) : w243711 (w925273 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact h (K 9) (w934940 (by norm_num) h')

end w439130.w409989.w451509
