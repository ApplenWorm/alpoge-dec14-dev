module
public import P.M18511

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

private theorem w295923 {x : ENNReal} {t : ℂ} (ht : t ≠ 0) (hx : 0 < x)
    (hx' : x < ⊤) : 0 < (‖t‖₊ : ENNReal) ^ 2 * x ∧ (‖t‖₊ : ENNReal) ^ 2 * x < ⊤ := by
  have ht' : (‖t‖₊ : ENNReal) ≠ 0 := by simpa using ht
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 ht') hx.ne', ENNReal.mul_lt_top ?_ hx'⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem w186106 : w015562 := by
  intro w864562 w553999 w093715 w663608 w025539 w098618 g
  obtain ⟨M₀, w140021, w352752⟩ := w864562 g
  refine ⟨M₀, w140021, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ m m' a ha w365541 hreg s
  obtain ⟨τ', σ, ε, w926297⟩ := w352752 M hM hdvd τ hτ L i y hy hζ w799057 F ρ hρ s
  obtain ⟨hS, hε, w441061, -, -, hsep⟩ := id w926297
  have h0 : ρ (X (w450659 hM)) ≠ 0 := by
    intro h
    apply w025539 g M hM L i τ hτ
    rw [← hρ]
    exact RingHom.mem_ker.2 h
  obtain ⟨c', hc'⟩ := w663608 g M hM L F ρ s τ' σ ε m' hS hε w441061 hsep hreg
  have hdm := w553999 g M hM L F ρ s τ' σ ε m m' (algebraMap L _ a) hS hε w441061 w365541
  have hra := w093715 g M L F ρ s τ' σ ε hS hε w441061 a
  have hm : ∀ᵐ z, w248793 hM m s τ' σ ε z = s a * c' := by
    filter_upwards [hdm, hra, hc'] with z h1 h2 h3
    rw [h1, h3, ← h2]
    rfl
  have e1 := w098618 g M hM L F ρ s τ' σ ε m' c' w926297 h0 hc'
  have e2 := w098618 g M hM L F ρ s τ' σ ε m (s a * c') w926297 h0 hm
  obtain ⟨hpos, hlt⟩ := hreg s
  rw [e1] at hpos hlt
  have hsa : s a ≠ 0 := (map_ne_zero s).2 ha
  rw [e2, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc]
  exact w295923 hsa hpos hlt

end w439130.w611278
