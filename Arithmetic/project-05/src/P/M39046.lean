module
public import P.M16860

@[expose] public section

namespace w387988.w206840

open w439130.V.w618655 w533159

private theorem w559945 {x y : ℝ} {a b c d e f : ℚ} (w557112 : a * d - b * c ≠ 0)
    (h₁ : (a : ℝ) * x + b * y = e) (h₂ : (c : ℝ) * x + d * y = f) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  have hdet' : (a : ℝ) * d - b * c ≠ 0 := by exact_mod_cast w557112
  refine ⟨(e * d - b * f) / (a * d - b * c), (a * f - c * e) / (a * d - b * c), ?_, ?_⟩
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination d * h₁ - b * h₂
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination a * h₂ - c * h₁

private theorem w442850 {P : Fin 4 → ℚ × ℚ} {i j k : Fin 4}
    (hc : ((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0)
    {x y : ℝ} (h : ∀ l, ∃ t : ℚ, (x - (P l).1) ^ 2 + (y - (P l).2) ^ 2 = (t : ℝ) ^ 2) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  obtain ⟨w109547, hi⟩ := h i
  obtain ⟨w210497, hj⟩ := h j
  obtain ⟨w420966, hk⟩ := h k
  refine w559945 (a := 2 * ((P j).1 - (P i).1)) (b := 2 * ((P j).2 - (P i).2))
    (c := 2 * ((P k).1 - (P i).1)) (d := 2 * ((P k).2 - (P i).2))
    (e := w109547 ^ 2 - w210497 ^ 2 + (P j).1 ^ 2 + (P j).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (f := w109547 ^ 2 - w420966 ^ 2 + (P k).1 ^ 2 + (P k).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (by contrapose! hc; linear_combination hc / 4) ?_ ?_
  · push_cast
    linear_combination hi - hj
  · push_cast
    linear_combination hi - hk

private theorem w172164 {e : ℕ} {x y : ℚ} (h : w536890 e ![x, y]) :
    w536890 e ![(x : ℝ), (y : ℝ)] := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have w573381 : ![(x : ℝ), (y : ℝ)] = algebraMap ℚ ℝ ∘ ![x, y] := by
    ext i; fin_cases i <;> simp
  rw [w573381, MvPolynomial.aeval_algebraMap_apply, hz, map_zero]

private def w165239 : Fin 4 → ℚ × ℚ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem w953784 : w589571 := by
  intro B hB
  have hR : w719882 B := by
    intro g P hP ⟨i, j, k, hc⟩ hg x y h
    obtain ⟨x₀, y₀, rfl, rfl⟩ := w442850 hc h
    refine w172164 (hB g P hP hg x₀ y₀ fun l ↦ ?_)
    obtain ⟨t, ht⟩ := h l
    exact ⟨t, by exact_mod_cast ht⟩
  refine ⟨hR, fun x y h₀ h₁ h₂ h₃ ↦ hR 1 w165239 ?_ ⟨0, 1, 2, by simp [w165239]⟩
    ?_ x y fun i ↦ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [w165239]
  · intro i
    fin_cases i <;> simp [w165239, w684569]
  · fin_cases i <;> simpa [w165239]

end w387988.w206840
