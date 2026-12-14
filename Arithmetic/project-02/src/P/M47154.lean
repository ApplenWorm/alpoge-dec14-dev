import P.M22060

noncomputable section

namespace w439130.w893729.v037641

open Module

theorem first : w166426 := by
  intro hW K W N _ _ _ _ _ Z w512847 A hA η hη
  have : Module.Finite K W := w512847.fin
  obtain ⟨C, w819175, hC⟩ := hW K W N Z w512847 (finrank K W)
  set n : ℝ := (finrank K W : ℝ) with hn
  have w143865 : 0 ≤ n := Nat.cast_nonneg _
  have w153770 : ∀ A' A'' : Submodule K W, A' ≤ A'' → 0 ≤ v857391 A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_mono h
    simp only [v857391]; linarith
  have w942278 : ∀ A' A'' : Submodule K W, A' < A'' → 1 ≤ v857391 A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) + 1 ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
    simp only [v857391]; linarith
  have w768924 : ∀ A' A'' : Submodule K W, v857391 A' A'' ≤ n := by
    intro A' A''
    have h1 : (finrank K A'' : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Submodule.finrank_le A''
    have h2 : (0 : ℝ) ≤ finrank K A' := Nat.cast_nonneg _
    simp only [v857391]; linarith
  have w069935 : ∀ A' : Submodule K W, v857391 A' A' = 0 := by intro A'; simp [v857391]
  have w860520 : ∀ A' : Submodule K W, v201174 Z 0 A' A' = 0 := by intro A'; simp [v201174]
  have w620601 : ∀ A' A'' : Submodule K W,
      v201174 Z 0 A' A'' = Z.B Z.H (Z.c A'') - Z.B Z.H (Z.c A') := by
    intro A' A''; simp [v201174, map_sub]
  set d : ℝ := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c A) with hd
  have w579870 : 0 ≤ d := by have := w512847.pos A; linarith
  have w350803 : ∀ A'', v201174 Z 0 A A'' ≤ d := by
    intro A''; rw [w620601]; have := w512847.pos A''; linarith
  set S : Set ℝ := (fun A'' => v201174 Z 0 A A'' / v857391 A A'') '' {A'' | A < A''} with hS
  have w061939 : A < ⊤ := lt_top_iff_ne_top.mpr hA
  have w901280 : S.Nonempty := ⟨_, ⊤, w061939, rfl⟩
  have w150316 : BddAbove S := by
    refine ⟨d, ?_⟩
    rintro x ⟨A'', w872062, rfl⟩
    have h1 := w942278 A A'' w872062
    rw [div_le_iff₀ (by linarith)]
    have := w350803 A''
    nlinarith
  set μs := sSup S with hμs
  have w076640 : 0 ≤ μs := by
    have h1 : v201174 Z 0 A ⊤ / v857391 A ⊤ ∈ S := ⟨⊤, w061939, rfl⟩
    have h2 := le_csSup w150316 h1
    have h3 : 0 ≤ v201174 Z 0 A ⊤ / v857391 A ⊤ := by
      apply div_nonneg
      · rw [w620601]; exact w579870
      · exact w153770 A ⊤ le_top
    linarith
  have w264725 : ∀ A'', A ≤ A'' → v201174 Z 0 A A'' ≤ μs * v857391 A A'' := by
    intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [w860520, w069935]; simp
    · have h1 : v201174 Z 0 A A'' / v857391 A A'' ∈ S := ⟨A'', h', rfl⟩
      have h2 := le_csSup w150316 h1
      have h3 := w942278 A A'' h'
      exact (div_le_iff₀ (by linarith)).mp h2
  set η' : ℝ := min (η / (n + 1)) (min 1 (η / (C * n ^ 4 + 1))) with w018422
  have w177481 : 0 ≤ C * n ^ 4 := by positivity
  have w264748 : 0 < η' := by
    simp only [w018422, lt_min_iff]
    refine ⟨by positivity, by norm_num, by positivity⟩
  have w502804 : η' * (n + 1) ≤ η := by
    have : η' ≤ η / (n + 1) := min_le_left _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have w496868 : η' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have w069987 : η' * (C * n ^ 4 + 1) ≤ η := by
    have : η' ≤ η / (C * n ^ 4 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have w693778 : η' ≤ η := by nlinarith
  obtain ⟨x, ⟨A₁, hA₁, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup w901280 (show μs - η' < μs by linarith)
  have hr1 := w942278 A A₁ hA₁
  set μ := v201174 Z 0 A A₁ / v857391 A A₁ with hμ
  have hx' : μs - η' < μ := hx
  have w052026 : v201174 Z 0 A A₁ = μ * v857391 A A₁ := by
    rw [hμ, div_mul_cancel₀]; linarith
  have w014110 : μ ≤ μs := by
    have := w264725 A₁ hA₁.le
    rw [hμ, div_le_iff₀ (by linarith)]; exact this
  refine ⟨A₁, μ, hA₁, w052026, by linarith, ?_, ?_, ?_⟩
  · intro A'' h
    have h1 := w264725 A'' h
    have h2 := w153770 A A'' h
    nlinarith
  · intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [w860520, w069935]; simp
    · have w872062 : A ≤ A'' := le_trans hA₁.le h
      have h1 := w264725 A'' w872062
      have h2 : v201174 Z 0 A₁ A'' = v201174 Z 0 A A'' - v201174 Z 0 A A₁ := by
        rw [w620601, w620601, w620601]; ring
      have h3 : v857391 A₁ A'' = v857391 A A'' - v857391 A A₁ := by simp only [v857391]; ring
      have h4 := w942278 A₁ A'' h'
      have h5 := w768924 A A₁
      rw [h2, w052026]
      have w911673 : (μs - μ) * v857391 A A₁ ≤ η' * n := by
        apply mul_le_mul (by linarith) h5 (by linarith) w264748.le
      have h7 : (η - η') * 1 ≤ (η - η') * v857391 A₁ A'' :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have w376869 : (η - η') * v857391 A₁ A'' ≤ (μ + η - μs) * v857391 A₁ A'' :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have w004267 : μs * v857391 A A'' = μs * v857391 A₁ A'' + μs * v857391 A A₁ := by rw [h3]; ring
      nlinarith
  · have w635002 : ∀ A'', A ≤ A'' → A'' ≤ A₁ →
        v857391 A A₁ * v201174 Z 0 A A'' ≤ v857391 A A'' * v201174 Z 0 A A₁ + η' * n ^ 2 := by
      intro A'' h1 h2
      have g1 := w264725 A'' h1
      have g2 := w153770 A A'' h1
      have w731638 := w768924 A A''
      have w969539 := w768924 A A₁
      have w120277 : v857391 A A₁ * v201174 Z 0 A A'' ≤ v857391 A A₁ * (μs * v857391 A A'') :=
        mul_le_mul_of_nonneg_left g1 (by linarith)
      have w393090 : μs * v857391 A A₁ ≤ v201174 Z 0 A A₁ + η' * v857391 A A₁ := by
        rw [w052026]; nlinarith
      have w002667 : v857391 A A'' * (μs * v857391 A A₁) ≤ v857391 A A'' * (v201174 Z 0 A A₁ + η' * v857391 A A₁) :=
        mul_le_mul_of_nonneg_left w393090 g2
      have w817409 : v857391 A A'' * v857391 A A₁ ≤ n * n :=
        mul_le_mul w731638 w969539 (by linarith) w143865
      have w029795 : η' * (v857391 A A'' * v857391 A A₁) ≤ η' * (n * n) :=
        mul_le_mul_of_nonneg_left w817409 w264748.le
      nlinarith
    have key := hC 0 (η' * n ^ 2) le_rfl (by positivity) A A₁ hA₁.le (w768924 A A₁) w635002
    have e1 : C * (η' * n ^ 2) ^ 2 ≤ η' * (C * n ^ 4) := by
      have : C * (η' * n ^ 2) ^ 2 = η' * (η' * (C * n ^ 4)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ w264748.le
      nlinarith
    simp only [mul_zero, zero_mul, add_zero] at key
    nlinarith

end w439130.w893729.v037641
