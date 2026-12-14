module
public import P.M97409
public import P.M41056
public import P.M58944
public import P.M38574

@[expose] public section

namespace w387988

private lemma w716625 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (n : ℕ) : P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem w787115 (w190408 : w616097) (w513829 : w207341) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) {L : PeriodPair}
    (hL : w266749 (W.map σ) L) (h : ¬ w188622 W σ) : IsIntegral ℤ (w420111 W) := by
  obtain ⟨γ, hγ, w776423⟩ := w531016 hL h
  obtain ⟨τ₀, c, A, hc, w119982, hA, hfix⟩ := w780132 hγ w776423
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := w577245 (w177084 τ₀) hc
  have heq : L'.lattice = L.lattice := by
    ext z
    rw [hL', w119982]
  have h₂ : L.g₂ = c ^ 4 * (w177084 τ₀).g₂ := by
    rw [← hg₂, PeriodPair.g₂, PeriodPair.g₂, w716625 heq]
  have h₃ : L.g₃ = c ^ 6 * (w177084 τ₀).g₃ := by
    rw [← hg₃, PeriodPair.g₃, PeriodPair.g₃, w716625 heq]
  obtain ⟨hc₄, w857313⟩ := hL
  rw [WeierstrassCurve.map_c₄] at hc₄
  rw [WeierstrassCurve.map_c₆] at w857313
  have e₄ : σ W.c₄ = c ^ 4 * w235363 τ₀ := by
    rw [w235363]
    linear_combination (-12) * hc₄ + 12 * h₂
  have e₆ : σ W.c₆ = c ^ 6 * w325411 τ₀ := by
    rw [w325411]
    linear_combination (-216) * w857313 + 216 * h₃
  have w534402 : σ W.Δ = c ^ 12 * w062041 τ₀ := by
    have hr := congrArg σ W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hr
    rw [e₄, e₆] at hr
    rw [w062041]
    linear_combination hr / 1728
  have hj : σ.toIntAlgHom (w420111 W) = w949631 τ₀ := by
    rw [← w513829 τ₀, RingHom.toIntAlgHom_apply, w420111, map_div₀, map_pow, e₄, w534402, w383786, mul_pow,
      show (c ^ 4) ^ 3 = c ^ 12 by ring, mul_div_mul_left _ _ (pow_ne_zero 12 hc)]
  exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hj ▸ w190408 A hA τ₀ hfix)

end w387988
