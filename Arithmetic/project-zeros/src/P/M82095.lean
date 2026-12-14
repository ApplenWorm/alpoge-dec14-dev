module

public import P.M10277
public import P.M98670
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

namespace w920300

open Complex

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def w970857 (ξ h x : ℝ) : ℝ :=
  max 0 (min 1 ((ξ + h - x) / h))

noncomputable def w519685 (ξ h : ℝ) (s : ℂ) : ℂ :=
  (((ξ + h : ℝ) : ℂ) ^ (s + 1) - ((ξ : ℝ) : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

noncomputable def v478720.w327473 (D : v478720 sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s) *
    w519685 ξ h s

end w920300
