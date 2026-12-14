module

public import P.M98670
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def w857576 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)

def w553128 (T : ℝ) (F : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (F τ) ∧ BoundedVariationOn (F τ) (Set.Icc 0 T) ∧
    ∀ u, u ∉ Set.Icc 0 T → F τ u = 0

noncomputable def w334233 (F : G → ℝ → ℝ) : G → ℝ → ℝ :=
  fun τ u => Real.exp (u / 2) * F τ u

noncomputable def w229162 (sh : G → ℕ → ℝ) (K0 : ℕ) (T δ : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊Real.exp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * Real.exp (-(δ * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * f (c ^ j * τ) u * Real.exp (-u)

noncomputable def target (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) (u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ T then u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) else 0

noncomputable def w089582 (u0 T : ℝ) : ℝ :=
  u0 * Real.log (1 + T / u0)

namespace v478720

noncomputable def v137121 (D : v478720 sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) : ℂ :=
  ∑ σ : G, D.coef σ k * ∑ τ : G, w857576 T (F (σ * τ)) t * starRingEnd ℂ (w857576 T (H τ) t)

noncomputable def v668546 (D : v478720 sh) (k : D.idx) (δ t : ℝ) : ℝ :=
  (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re

noncomputable def w874905 (D : v478720 sh) (T δ : ℝ) (F : G → ℝ → ℝ) : ℝ :=
  ∑ k, ∫ t : ℝ, D.v668546 k δ t * (D.v137121 T k F F t).re

noncomputable def w172219 (D : v478720 sh) (T δ : ℝ) (F : G → ℝ → ℝ) : ENNReal :=
  ∑ k, ∫⁻ t : ℝ, ENNReal.ofReal (|D.v668546 k δ t| * ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2)

noncomputable def w502354 (D : v478720 sh) : ℝ :=
  ∑ k, ∑ σ : G, ‖D.coef σ k‖

end v478720

end w920300
