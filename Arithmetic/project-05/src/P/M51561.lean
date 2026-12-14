module
public import P.M93393

@[expose] public section

namespace w439130.w966260.w738162

theorem w880399 : w322188 := by
  intro a lam n W hW ha hn
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have han := abs_le.1 ha
  have w605702 : 0 < lam := by
    by_contra hl
    push_neg at hl
    nlinarith [abs_nonneg a]
  have h1 := Int.floor_le (a / lam)
  have h2 := Int.lt_floor_add_one (a / lam)
  have w974735 : a / lam < W := (div_lt_iff₀ w605702).2 (by linarith [han.2])
  have hlo : -(W : ℝ) < a / lam := (lt_div_iff₀ w605702).2 (by linarith [han.1])
  refine ⟨⌊a / lam⌋, ?_, ?_, ?_⟩
  · have e1 : (⌊a / lam⌋ : ℝ) < W := lt_of_le_of_lt h1 w974735
    have e2 : -(W : ℝ) - 1 < ⌊a / lam⌋ := by linarith
    have w791086 : ⌊a / lam⌋ < (W : ℤ) := by exact_mod_cast e1
    have w376330 : -(W : ℤ) - 1 < ⌊a / lam⌋ := by exact_mod_cast e2
    rw [abs_le]
    constructor <;> omega
  · have := (le_div_iff₀ w605702).1 h1
    linarith
  · have := (div_lt_iff₀ w605702).1 h2
    linarith

end w439130.w966260.w738162
