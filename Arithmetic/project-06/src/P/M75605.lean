module
public import P.M61247
public import P.M58944
public import P.M14613
public import P.M78374

@[expose] public section

namespace w387988

private theorem w970682 (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : w464293 L L' s) (hs'' : w464293 M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [w110336 hs'', w110336 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [w143140 hs'', w143140 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

theorem w986654 (hU : w778656) (hF : w513139) : w964947 := by
  intro F _ _ W₁ W₂ σ α τ hΔ₁ w214667 ⟨L₁, L₂, hL₁, hL₂, hmul⟩
  have w533398 : (W₁.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ₁
  have w929389 : (W₂.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 w214667
  obtain ⟨M₁, hM₁⟩ := hU _ w533398
  rcases eq_or_ne α 0 with rfl | hα
  · obtain ⟨M₂, hM₂⟩ := hU _ w929389
    refine ⟨M₁, M₂, hM₁, hM₂, fun ω _ => ?_⟩
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', w133265, w280558, w507233, -⟩ := w577245 L₂ hα
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω => (w133265 ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := w444162 hle
  rw [← WeierstrassCurve.map_map] at hM₁
  obtain ⟨L'', s'', hs'', e, he⟩ := w792205 hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  have w740072 : τ α ≠ 0 := (map_ne_zero _).2 hα
  have h₂ : M₁.g₂ = τ L₁.g₂ := by
    rw [hM₁.1, hL₁.1, WeierstrassCurve.map_c₄, map_div₀, map_ofNat]
    rfl
  have h₃ : M₁.g₃ = τ L₁.g₃ := by
    rw [hM₁.2, hL₁.2, WeierstrassCurve.map_c₆, map_div₀, map_ofNat]
    rfl
  obtain ⟨w440237, w302570⟩ := w970682 (τ : ℂ →+* ℂ) hs hs'' e
    (fun t => (he t).1) h₂ h₃
  obtain ⟨M₂, w513314, w715012, w979022, -⟩ := w577245 L'' (inv_ne_zero w740072)
  rw [WeierstrassCurve.map_map] at hM₁
  refine ⟨M₁, M₂, hM₁, ⟨?_, ?_⟩, fun ω hω => ?_⟩
  · rw [w715012, w440237, w280558, hL₂.1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [w979022, w302570, w507233, hL₂.2, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [w513314, ← mul_assoc, inv_mul_cancel₀ w740072, one_mul]
    exact hs''.1 hω

end w387988
