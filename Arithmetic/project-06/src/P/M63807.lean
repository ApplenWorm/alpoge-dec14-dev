module
public import P.M82107

@[expose] public section

namespace w387988

private lemma w753726 {ω : ℂ} {t n : ℤ} (w310437 : ω ^ 2 = t * ω - n)
    (ht : t ^ 2 < 4 * n) : ω ≠ t - ω := by
  intro h
  have h0 : ((t ^ 2 - 4 * n : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (2 * ω - t) * h - 4 * w310437
  have : t ^ 2 - 4 * n = 0 := by exact_mod_cast h0
  omega

private lemma w578615 {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  simpa using τ.symm_apply_eq.mpr h.symm

private lemma w453924 {F : Type} [Field F] {σ : F →+* ℂ} {τ ρ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) (hρ : (ρ : ℂ →+* ℂ).comp σ = σ) :
    ((τ.trans ρ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h1 : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  have h2 : ρ (σ x) = σ x := by simpa using RingHom.congr_fun hρ x
  simp [h1, h2]

theorem w301288 {F : Type} [Field F] (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} {ω : ℂ}
    {t n : ℤ} (w310437 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (w789082 : ∀ β ∈ w036980 L₁ L₂, β * ω ∈ w036980 L₁ L₂) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ w036980 L₁ L₂) (w552367 : β₀ ≠ 0)
    (hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ w036980 L₁ L₂, τ β ∈ w036980 L₁ L₂)
    (hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω)
    (w789389 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → ∀ β ∈ w036980 L₁ L₂, τ β = β) :
    ∃ x ∈ w036980 L₁ L₂, x ≠ 0 ∧ ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ x = x := by
  by_cases w264725 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω
  · exact ⟨β₀, hβ₀, w552367, fun τ hτ => w789389 τ hτ (w264725 τ hτ) β₀ hβ₀⟩
  simp only [not_forall] at w264725
  obtain ⟨τ₁, hτ₁, w873819⟩ := w264725
  have w713276 := w753726 w310437 ht
  have w956179 : τ₁ ω = t - ω := (hω τ₁ hτ₁).resolve_left w873819
  have w399197 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = t - ω →
      ∀ β ∈ w036980 L₁ L₂, τ β = τ₁ β := by
    intro τ hτ w943983 β hβ
    have hfix : (τ.trans τ₁.symm) ω = ω := by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, w943983, w956179]
    have := w789389 _ (w453924 hτ (w578615 hτ₁)) hfix β hβ
    rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] at this
  have hinv : ∀ β ∈ w036980 L₁ L₂, τ₁ (τ₁ β) = β := by
    intro β hβ
    have hfix : (τ₁.trans τ₁) ω = ω := by
      rw [RingEquiv.trans_apply, w956179, map_sub, map_intCast, w956179]
      ring
    simpa using w789389 _ (w453924 hτ₁ hτ₁) hfix β hβ
  have hsum : ∀ β ∈ w036980 L₁ L₂, β + τ₁ β ∈ w036980 L₁ L₂ ∧
      ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ (β + τ₁ β) = β + τ₁ β := by
    intro β hβ
    have hβ' := hH τ₁ hτ₁ β hβ
    refine ⟨add_mem hβ hβ', fun τ hτ => ?_⟩
    rcases hω τ hτ with w943983 | w943983
    · rw [map_add, w789389 τ hτ w943983 β hβ, w789389 τ hτ w943983 _ hβ']
    · rw [map_add, w399197 τ hτ w943983 β hβ, w399197 τ hτ w943983 _ hβ', hinv β hβ, add_comm]
  by_cases h0 : β₀ + τ₁ β₀ = 0
  · have w325393 := w789082 β₀ hβ₀
    obtain ⟨hmem, hfix⟩ := hsum _ w325393
    refine ⟨_, hmem, ?_, hfix⟩
    have w607208 : τ₁ β₀ = -β₀ := by linear_combination h0
    rw [map_mul, w607208, w956179]
    have h2 : (2 : ℂ) * ω - t ≠ 0 := fun h => w713276 (by linear_combination h)
    have : β₀ * ω + -β₀ * (t - ω) = β₀ * (2 * ω - t) := by ring
    rw [this]
    exact mul_ne_zero w552367 h2
  · obtain ⟨hmem, hfix⟩ := hsum _ hβ₀
    exact ⟨_, hmem, h0, hfix⟩

end w387988
