module
public import P.M39924
import P.M91246
import P.M58944

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma w898747 {c₄ c₆ e₄ e₆ : ℂ} (hc : c₄ ^ 3 ≠ c₆ ^ 2) (he : e₄ ^ 3 ≠ e₆ ^ 2)
    (hK : e₄ ^ 3 * c₆ ^ 2 = c₄ ^ 3 * e₆ ^ 2) : ∃ μ : ℂ, μ ≠ 0 ∧ c₄ = μ ^ 4 * e₄ ∧ c₆ = μ ^ 6 * e₆ := by
  by_cases h4 : c₄ = 0
  · have w911673 : c₆ ≠ 0 := by rintro rfl; simp [h4] at hc
    have w908112 : e₄ = 0 := by  simpa [h4, w911673] using hK
    have w439291 : e₆ ≠ 0 := by  rintro rfl; simp [w908112] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ / e₆) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact w911673 (by simpa [w439291] using hμ.symm)
    refine ⟨μ, hμ0, by simp      [h4, w908112], ?_⟩
    rw [hμ]; field_simp
  by_cases w911673 : c₆ = 0
  · have w439291 : e₆ = 0 := by simpa [h4, w911673] using hK.symm
    have w908112 : e₄ ≠ 0 := by rintro rfl; simp [w439291] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₄ / e₄) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact h4 (by simpa [w908112] using hμ.symm)
    refine ⟨μ, hμ0, ?_, by simp  [w911673, w439291]⟩
    rw [hμ]; field_simp
  have w908112 : e₄ ≠ 0 := by
    rintro rfl
    have : c₄ ^ 3 * e₆ ^ 2 = 0 := by simpa [w911673] using hK.symm
    have w439291 : e₆ = 0 := by simpa [h4] using this
    simp [w439291] at he
  have w439291 : e₆ ≠ 0 := by
    rintro rfl
    have : e₄ ^ 3 * c₆ ^ 2 = 0 := by simpa using hK
    simp [w908112, w911673] at this
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ * e₄ / (e₆ * c₄)) (by norm_num : 0 < 2)
  have w221587 : ν ≠ 0 := by
    rintro rfl
    exact div_ne_zero (mul_ne_zero w911673 w908112) (mul_ne_zero w439291 h4) (by simpa using hν.symm)
  refine ⟨ν, w221587, ?_, ?_⟩
  · rw [show ν ^ 4 = (ν ^ 2) ^ 2 by ring, hν]
    field_simp
    linear_combination -hK
  · rw [show ν ^ 6 = (ν ^ 2) ^ 3 by ring, hν]
    field_simp
    linear_combination -hK

theorem w069008 {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (w420111 V) = w420111 W) (h : w182528 W) : w182528 V := by
  intro σ L hL α hα
  let τ₀ : F →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := F) (M := ℂ)).toRingHom
  obtain ⟨g, hg⟩ := w081133 (τ₀.comp (algebraMap K F)) σ
  set τ : F →+* ℂ := (g : ℂ →+* ℂ).comp τ₀ with w357142
  have hτ : ∀ x, τ (algebraMap K F x) = σ x := fun x ↦ hg x
  have w076518 : σ V.Δ ≠ 0 := (map_ne_zero σ).2 hV
  have w221372 : τ W.Δ ≠ 0 := (map_ne_zero τ).2 hW
  have w346052 : τ W.c₄ ^ 3 / τ W.Δ = σ V.c₄ ^ 3 / σ V.Δ := by
    have := congrArg τ hj
    simp only [w420111, map_div₀, map_pow, hτ] at this
    exact this.symm
  have w433663 := congrArg σ V.c_relation
  have w076686 := congrArg τ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at w433663 w076686
  have w093242 : σ V.c₄ ^ 3 ≠ σ V.c₆ ^ 2 := by
    intro h0; apply w076518; linear_combination w433663 / 1728 + h0 / 1728
  have w673740 : τ W.c₄ ^ 3 ≠ τ W.c₆ ^ 2 := by
    intro h0; apply w221372; linear_combination w076686 / 1728 + h0 / 1728
  have hK : σ V.c₄ ^ 3 * τ W.c₆ ^ 2 = τ W.c₄ ^ 3 * σ V.c₆ ^ 2 := by
    rw [div_eq_div_iff w221372 w076518] at w346052
    linear_combination 1728 * w346052 - τ W.c₄ ^ 3 * w433663 + σ V.c₄ ^ 3 * w076686
  obtain ⟨μ, hμ0, h4, w911673⟩ := w898747 w673740 w093242 hK
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := w577245 L hμ0
  have hPL : w266749 (W.map τ) L' := by
    obtain ⟨h₂, h₃⟩ := hL
    refine ⟨?_, ?_⟩
    · rw [hg₂, h₂, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄, h4]; ring
    · rw [hg₃, h₃, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆, w911673]; ring
  refine h τ L' hPL α fun ω hω ↦ ?_
  rw [hL'] at hω ⊢
  have := hα _ hω
  rwa [mul_left_comm]

end w387988.v622112
