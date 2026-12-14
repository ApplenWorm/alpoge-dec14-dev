module
public import P.M44901
public import P.M66152

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w694114

theorem w626823 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)
    (ω : v052466) {w844017 m : ℕ} {T η : ℝ} {K w761373 w482318 w269095 W w975295 : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ w761373)
    (hAB : 4 * (w761373 + 1) ≤ w482318) (w142865 : w761373 ≤ w975295) (hBg : 1 ≤ w269095) (hm : 1 ≤ m)
    (w503192 : ω.v804745 w844017 (2 * w844017)) (w998374 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (w844017 : ℝ)) ≤ T)
    (w502370 : Real.log (2 * (w844017 : ℝ)) ≤ T) (hΛ : T ^ ((w269095 + w761373) * 20) ≤ ω.Λ) (w458178 : 0 < η)
    (w103363 : η ≤ 1 / 50) (w040200 : (K : ℝ) ≤ T) (w731737 : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (w844017 : ℝ))
    (w439742 : T ^ W ≤ ω.Λ) (w223238 : w.w183439 ω w844017 (T ^ w975295)⁻¹) (w916902 : w.w809109 ^ 10 ≤ T) :
    ∃ (sc sc₁ : w816080) (g : w566519), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ w761373)⁻¹ ∧
      sc.τ = (T ^ w482318)⁻¹ ∧ sc.G = T ^ w269095 ∧ sc.lo = w844017 ∧ sc.Y = 2 * w844017 ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ w761373)⁻¹ ∧ sc₁.τ = (T ^ w482318)⁻¹ ∧ sc₁.G = T ^ w269095 ∧
      sc₁.lo = w844017 ∧ sc₁.Y = 2 * w844017 ∧ g.β = T ^ w482318 ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ w482318 → (T ^ w482318 * T₀) ^ j ≤ T ^ W →
        (T ^ w975295)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.w819806 j sc g T₀) ∧
      ∀ j : ℕ, j ≤ w761373 → (T ^ w482318 * T) ^ j ≤ T ^ W → w.w451918 j sc g := by
  have w857782 : 1 ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have w438916 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ w857782 h
  have w735590 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos w404670 n
  have w479972 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := w438916 1 n h; rwa [pow_one] at this
  have w743664 : T ≤ T ^ w269095 := w479972 w269095 hBg
  have w251178 : (T ^ w761373)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ w404670 (w479972 w761373 hA1)
  have w239805 : (T ^ w482318)⁻¹ ≤ ((T ^ w761373)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (w735590 _) (w438916 _ _ (by omega))
  have w147832 : (T ^ w269095 / (T ^ w761373)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, w938523, w626896, w964053, w064481, w550572, w366077, w340349, w548842⟩ := w550297 ω w503192 (by omega)
    w998374 (by linarith) w743664 (inv_pos.2 (w735590 w761373)) w251178 (inv_pos.2 (w735590 w482318)) w239805 w147832
  obtain ⟨sc₁, w563930, w709795, w952356, w310858, w142746, w596979, w443357, w750563⟩ := w550297 ω w503192 le_rfl
    (by rw [Nat.cast_one, one_mul]; exact w502370) (by linarith) w743664 (inv_pos.2 (w735590 w761373)) w251178
    (inv_pos.2 (w735590 w482318)) w239805 w147832
  obtain ⟨g, w312361, w486733, w333139⟩ : ∃ g : w566519, g.β = T ^ w482318 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ w482318, η, K, w735590 w482318, w458178, w103363⟩, rfl, rfl, rfl⟩
  have w193087 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ w482318 → (T ^ w482318 * T₀) ^ j ≤ T ^ W →
      (T ^ w975295)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.w819806 j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have w125360 := w178017.w183439.mono w h4 w223238
    refine ⟨?_, ?_, w916902.trans h1⟩
    · unfold w386538
      rw [w333139, w486733, w312361, w340349, w938523, w548842, Nat.floor_natCast]
      exact ⟨w040200.trans h1, w731737.trans h1, h2, h3.trans hYW, h3.trans w439742, rfl, w125360.1, le_rfl⟩
    · rw [w938523, w340349, Nat.floor_natCast]; exact w125360
  refine ⟨sc, sc₁, g, w938523, w626896, w964053, w064481, w550572, w366077, w340349, w548842, w563930, w709795, w952356, w310858, w142746, w596979,
    w443357, w750563, w312361, w486733, w333139, w193087, fun j hj h3 => ?_⟩
  have hwl : w.w819806 j sc g sc.T := by
    rw [w964053]
    exact w193087 j T le_rfl (w438916 _ _ (by omega)) h3 (inv_anti₀ (w735590 j) (w438916 _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [w064481, w964053]; exact inv_anti₀ (w735590 j) (w438916 _ _ hj)
  · rw [w312361, w550572]

end w883580.Field.v690086.w694114
