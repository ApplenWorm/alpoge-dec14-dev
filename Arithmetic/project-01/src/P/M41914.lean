module
public import P.M18511

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

theorem w495855 : w710166 := by
  intro w864562 hMul w093715 w663608 w025539 w098618 g
  obtain ⟨M₀, w140021, w930227⟩ := w864562 g
  refine ⟨M₀, w140021, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hcone m m' hreg w789555 s
  obtain ⟨τ', σ, ε, hp⟩ := w930227 M hM hdvd τ hτ L i y hy hζ w799057 F ρ hcone s
  obtain ⟨hτ', hε, w441061, -, -, hsep⟩ := id hp
  have w966046 : ρ (X (w450659 hM)) ≠ 0 := by
    intro h
    apply w025539 g M hM L i τ hτ
    unfold w099430 at hcone
    rw [← hcone]
    exact RingHom.mem_ker.mpr h
  obtain ⟨c', hc'⟩ := w663608 g M hM L F ρ s τ' σ ε m' hτ' hε w441061 hsep hreg
  have w365541 : m.v489398 = (1 : w508860 hM ρ) • m'.v489398 := by
    rw [one_smul]
    exact w789555
  have hd := hMul g M hM L F ρ s τ' σ ε m m' 1 hτ' hε w441061 w365541
  have h1 := w093715 g M L F ρ s τ' σ ε hτ' hε w441061 1
  have hc : ∀ᵐ z, w248793 hM m s τ' σ ε z = c' := by
    filter_upwards [hd, h1, hc'] with z hz w200873 hcz
    have w313712 : ((1 : w508860 hM ρ) : F) = algebraMap L F 1 := by simp
    rw [hz, hcz, w313712, w200873, map_one, one_mul]
  rw [w098618 g M hM L F ρ s τ' σ ε m c' hp w966046 hc, w098618 g M hM L F ρ s τ' σ ε m' c' hp w966046 hc']

end w439130.w611278
