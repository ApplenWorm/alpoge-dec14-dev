module

public import P.M04716
public import P.M29208

@[expose] public section

namespace w920300.w637037

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def w293982 (T : ℝ) (F : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (z * u)

noncomputable def w061942 (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (y : ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (σ * τ) u

noncomputable def w996487 (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (z : ℂ) : ℂ :=
  ∑ τ : G, w293982 T (F (σ * τ)) z * w293982 T (F τ) (-z)

end w920300.w637037
