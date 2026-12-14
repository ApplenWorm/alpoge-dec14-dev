import P.M74154

namespace w439130.w906888
open NumberField

theorem w735406 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w370835 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem w596125 {F : Type} [Field F] [NumberField F] {T : w673368} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (w513829 : 0 < J) (hV : w639301 T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, w370835 (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have w294678 := (hV.w031609 r hr f hf).2
  have w475834 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left w513829.le (by linarith)
  have h0 := w735406 (y r.z f.ϖ)
  exact ⟨div_nonneg h0 w513829.le, (div_le_one w513829).2 (by linarith)⟩

end w439130.w906888
