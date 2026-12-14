module
public import P.M76072

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial w387988.w897473

private theorem w402053 {k K : Type} [Field k] [Field K] [Algebra k K] {t s : K}
    (ht : Transcendental k t) (hs : s ≠ 0) : LinearIndependent k ![s, t * s] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have hp : aeval t (C a + C b * X) = 0 := by
    have : (algebraMap k K a + algebraMap k K b * t) * s = 0 := by
      simp only [Algebra.smul_def] at h
      linear_combination h
    simpa [hs] using this
  have h0 : C a + C b * X = 0 := by
    by_contra w713276
    exact ht ⟨_, w713276, hp⟩
  exact ⟨by simpa using congr_arg (coeff · 0) h0, by simpa using congr_arg (coeff · 1) h0⟩

theorem w618493 : w678356 := by
  intro w418967 w477261 hconst w694793 k K _ _ _ _ f t y hf w795580 w245098
  have w459568 : w030724 k K := hconst k K f t y hf (by omega) w245098
  have hy2 : y ^ 2 = aeval t f := by
    have := w245098.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have hy : y ≠ 0 := by
    rintro rfl
    have w029106 : f ≠ 0 := by
      rintro rfl
      simp at w795580
    exact w245098.transcendental ⟨f, w029106, by rw [← hy2]; ring⟩
  obtain ⟨hr₁, hr₂⟩ := w694793 k K f t y hf w795580 hy2 hy
  obtain ⟨𝓑, rfl, -⟩ := w418967 k K w459568 t w245098.transcendental
  obtain ⟨-, hsub, -, -, hbij⟩ := w477261 k K 𝓑
  let L : K →ₗ[k] Ω[K⁄k] :=
    (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K 𝓑.t)).restrictScalars k
  have hle : w097822 k K ≤ (Submodule.span k (Set.range 𝓑.s)).map L := by
    intro ω hω
    obtain ⟨s, rfl⟩ := hbij.2 ω
    exact ⟨s, hsub s hω, rfl⟩
  have := FiniteDimensional.span_of_finite k (Set.finite_range 𝓑.s)
  have : FiniteDimensional k (w097822 k K) := Submodule.finiteDimensional_of_le hle
  let v : Fin 2 → w097822 k K := ![⟨_, hr₁⟩, ⟨_, hr₂⟩]
  have w573381 : LinearIndependent k v := by
    refine LinearIndependent.of_comp (w097822 k K).subtype ?_
    convert (w402053 w245098.transcendental (inv_ne_zero hy)).map' L
      (LinearMap.ker_eq_bot.2 hbij.1) using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨w459568, by simpa [w236986] using w573381.fintype_card_le_finrank⟩

end w387988.w623502
