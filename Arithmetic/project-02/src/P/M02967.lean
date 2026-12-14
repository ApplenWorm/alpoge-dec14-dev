import P.M52838

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure w147075 (φ f : B) (b : Fin k → B) (u : w209440 k d) (Δ : MvPolynomial (Fin 1) ℂ)
    (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop extends w449565 φ f b u x where
  w946033 : (w349048 u Δ).w169128
  w213036 : w161478 u Δ
  regular : ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.w482450 univ, h z = x z y) ↔ v024771 u Δ h

structure w267399 (u : w209440 k d) (Δ : MvPolynomial (Fin 1) ℂ) (β : ℂ) {ι : Type} [Fintype ι] (e : ι → ℕ)
    (σ : ι → ℂ → ℂ × ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  index_pos : ∀ i, 0 < e i
  sum : ∑ i, e i = k
  mem : ∀ i, ∀ s ∈ w940834 (e i) r, σ i s ∈ u.w482450 univ ∧ (σ i s).1 = β + s ^ e i
  unique : ∀ z ∈ u.w482450 (ball β r), ∃! p : ι × ℂ, p.2 ∈ w940834 (e p.1) r ∧ σ p.1 p.2 = z
  w499379 : ∀ h, (w349048 u Δ).w750543 h → ∀ i, DifferentiableOn ℂ (h ∘ σ i) (w940834 (e i) r)

end w439130.w705092.w742786
