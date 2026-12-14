module
public import P.M91382
public import P.M94491
public import P.M41587
public import P.M63585
public import P.M77296
public import P.M38574
public import P.M25666
public import P.M41056
public import P.M95332
public import P.M77971
public import P.M19085
public import P.M10344
public import P.M98443
public import P.M63807
public import P.M27313
public import P.M72412
public import P.M05166
public import P.M59082

@[expose] public section

namespace w387988

open Module

private theorem w143783 {F : Type} [Field F] (W : WeierstrassCurve F) {σ : F →+* ℂ}
    {τ : ℂ ≃+* ℂ} (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
  rw [WeierstrassCurve.map_map, hτ]

private theorem w578615 {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have hx : τ (σ x) = σ x := RingHom.congr_fun hτ x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  rw [← hx, RingEquiv.symm_apply_apply, hx]

private theorem w381707 {K K' : Type} [Field K] [Field K'] (W : WeierstrassCurve K)
    (f : K →+* K') :
    w420111 (W.map f) = f (w420111 W) := by
  simp only [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem w074051 (hU : w778656) (hF : w513139)
    (hS : w512307) (w190408 : w616097) (w513829 : w207341) {F : Type} [Field F]
    [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (w214667 : W₂.Δ ≠ 0) {p : ℕ}
    (hp : p.Prime) (w657095 : 144 * 480 * finrank ℚ F + 1 < p) (hcong : w999710 W₁ W₂ p)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : w266749 (W₁.map σ) L₁)
    (hL₂ : w266749 (W₂.map σ) L₂) {α : ℂ} (hα : α ∈ w036980 L₁ L₂) (hα0 : α ≠ 0)
    (w672386 : ¬ w188622 W₁ σ) : w300788 W₁ W₂ := by
  have := Fact.mk hp
  obtain ⟨ω, t, n, w049410, w310437, ht, w124650⟩ :=
    w821669 (w531016 hL₁ w672386)
  have w789082 : ∀ β ∈ w036980 L₁ L₂, β * ω ∈ w036980 L₁ L₂ := fun β hβ z hz ↦ by
    rw [mul_assoc]
    exact hβ _ (w049410 z hz)
  obtain ⟨e₁, e₂, he₁, he₂, hc⟩ := w286449 hU hF W₁ W₂ hΔ₁ w214667 σ hp hcong
  have hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ w036980 L₁ L₂, τ β ∈ w036980 L₁ L₂ := fun τ hτ β hβ ↦
    w897825 (τ := τ) hF (w143783 W₁ hτ) (w143783 W₂ hτ) hL₁ hL₂ hβ
  have hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω := by
    intro τ hτ
    have h2 : τ ω ^ 2 = t * τ ω - n := by
      have := congrArg τ w310437
      simpa only [map_pow, map_sub, map_mul, map_intCast] using this
    have h0 : (τ ω - ω) * (τ ω - (t - ω)) = 0 := by linear_combination h2 - w310437
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨N, w595136, w502249⟩ := w971020 w124650 hα hα0
  have w432456 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
      ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ w036980 L₁ L₂, τ β = u * β := fun τ hτ w943983 ↦
    w176139 hα hα0 w595136 w502249 τ w943983 (hH τ hτ)
      (hH τ.symm (w578615 hτ))
  obtain ⟨w218460, w939993⟩ := w812011 hF hL₁ hL₁ w049410
  have hN := w199356 hF hL₁ he₁ w310437 ht w124650 w939993
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  by_cases hA : ∀ β ∈ w036980 L₁ L₂,
      ∀ Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point,
      (∀ z, Ψ (w778996 _ L₁ z) = w778996 _ L₂ (β * z)) →
        ∃ a b : ZMod p, w496457 e₁ e₂ Ψ = a • 1 + b • w496457 e₁ e₁ w218460
  ·
    have hp3 : 3 ≤ p := by omega
    have w789389 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
        ∀ β ∈ w036980 L₁ L₂, τ β = β := by
      intro τ hτ w943983
      obtain ⟨u, hu, huH⟩ := w432456 τ hτ w943983
      exact w380151 hF hL₁ hL₂ hp3 he₁ he₂ w049410 w939993 hA τ
        (w143783 W₁ hτ) (w143783 W₂ hτ) (hc τ _ _ hτ) w943983 hα hα0 hu huH
    obtain ⟨x, hx, hx0, w941451⟩ := w301288 σ w310437 ht w789082 hα hα0 hH hω w789389
    have halg : IsAlgebraic ℚ x :=
      w729591 hU hF F W₁ W₂ σ x hΔ₁ w214667 ⟨L₁, L₂, hL₁, hL₂, hx⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp (w622354 σ halg w941451)
    refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, hx⟩
    rintro rfl
    exact hx0 (map_zero σ)
  ·
    push Not at hA
    obtain ⟨β₁, hβ₁, Ψ₁, w857824, hX⟩ := hA
    have w092446 : IsAlgebraic ℚ α :=
      w729591 hU hF F W₁ W₂ σ α hΔ₁ w214667 ⟨L₁, L₂, hL₁, hL₂, hα⟩
    have h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (α ^ 12) = α ^ 12 := by
      intro τ hτ w943983
      obtain ⟨u, hu, huH⟩ := w432456 τ hτ w943983
      rw [map_pow, huH α hα, mul_pow, hu, one_mul]
    obtain ⟨K, w539050, w776595, w807033, w651674, w500163⟩ := w348672 σ w310437 w092446 h12
    have : NumberField K := @NumberField.mk _ _ inferInstance w539050
    let f : F →+* K := σ.codRestrict K w807033
    have hf : (algebraMap K ℂ).comp f = σ := RingHom.ext fun _ ↦ rfl
    have hfix : ∀ τ : ℂ ≃+* ℂ, (∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ x) →
        (τ : ℂ →+* ℂ).comp σ = σ ∧ τ ω = ω ∧ ∀ β ∈ w036980 L₁ L₂, τ β = β := by
      intro τ hK
      have hτ : (τ : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun x ↦ hK ⟨σ x, w807033 x⟩
      have w943983 : τ ω = ω := hK ⟨ω, w651674⟩
      have w740072 : τ α = α := hK ⟨α, w500163⟩
      obtain ⟨u, -, huH⟩ := w432456 τ hτ w943983
      have hu1 : u = 1 :=
        mul_right_cancel₀ hα0 ((huH α hα).symm.trans (w740072.trans (one_mul α).symm))
      exact ⟨hτ, w943983, fun β hβ ↦ by rw [huH β hβ, hu1, one_mul]⟩
    have w102701 : w526576 (W₁.map f) p :=
      w100986 hU hF W₁ hΔ₁ σ (algebraMap K ℂ) f hf hp he₁ fun τ h hK ↦ by
        obtain ⟨hτ, w943983, w157987⟩ := hfix τ hK
        exact w134080 hF hL₁ hL₂ he₁ he₂ w049410 w939993 hN hβ₁ w857824 hX τ h
          (w143783 W₂ hτ) (hc τ _ _ hτ) w943983 (w157987 β₁ hβ₁)
    have w843004 : (W₁.map f).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero f).mpr hΔ₁
    have hj : IsIntegral ℤ (w420111 (W₁.map f)) := by
      rw [w381707]
      exact (w787115 w190408 w513829 W₁ σ hL₁ w672386).map f.toIntAlgHom
    have hle := w887536 hS (W₁.map f) w843004 hp hj w102701
    omega

end w387988
