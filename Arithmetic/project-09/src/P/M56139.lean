module

public import P.M31031
import P.M18389

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v887503
variable {L : Type*} [Lattice L] [w529494 L]
theorem w445339 (F : v887503 L) : w559117 F F = 0 := le_antisymm (by
  simpa using w882347 le_rfl (w439325 F le_rfl) (w439325 F le_rfl))
  (w789930 F F)
theorem w967401 (F G : v887503 L) : w559117 F G = w559117 G F := by simp only [w559117, add_comm]
private theorem w841766 {F G : v887503 L} (h : w559117 F G ≤ 0) : F = G :=
  v887503.ext (w919496.w015167 (le_antisymm
    ((w256936 F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (w919496.w678893 _ _)))
theorem w935949 (F G H : v887503 L) : w559117 F H ≤ w559117 F G + w559117 G H := by
  rcases le_or_gt (w559117 F G) 0 with h₁ | h₁
  · rw [w841766 h₁, w445339, zero_add]
  rcases le_or_gt (w559117 G H) 0 with h₂ | h₂
  · rw [w841766 h₂, w445339, add_zero]
  exact w838428 F G H h₁ h₂
theorem w745713 {F G : v887503 L} (h : w559117 F G = 0) : F = G := w841766 h.le
instance : MetricSpace (v887503 L) where
  dist := w559117
  dist_self := w445339
  dist_comm := w967401
  dist_triangle := w935949
  eq_of_dist_eq_zero := w745713
theorem w299754 (F G : v887503 L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (w282760 F G r + w282760 G F r)) := rfl
theorem w254733 (F G : v887503 L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (w529494.rank L) ∧
    (∀ r, w282760 F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, w282760 G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (w361651 F G).imp fun _ h => ⟨h.mass, h.w888895, h.w188749, h.w821446⟩
theorem w119537 (F G : v887503 L) : IntegrableOn (w282760 F G) (Set.Ioi 0) := w686134 F G
theorem w836243 (F G : v887503 L) : w919496.v560712 F.pt G.pt ≤ √(w529494.rank L) * dist F G := w256936 F G
theorem w383946 : Continuous (w907786 : v887503 L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(w529494.rank L)) fun F G =>
    (w919496.w318761 F.pt G.pt).trans (w836243 F G)).continuous
theorem w071193 (s : ℝ) (F G : v887503 L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [w299754, w282760, w488223, w529494.w600119 _ s, w529494.w413175]
theorem w267539 (s : ℝ) (F G : v887503 L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.w907786 - G.w907786) + s ^ 2 * w529494.rank L :=
  w450121 s F G
theorem w704993 (F H : v887503 L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ w529494.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (w529494.shift β F.pt) - val (H.pt ⊓ w529494.shift β F.pt)) := by
  have low : ∀ β, val (w529494.shift β F.pt) - val (H.pt ⊓ w529494.shift β F.pt) = w282760 F H (-β) := fun β => by
    rw [w282760, ← w529494.w413175 β, ← w529494.shift_add, add_neg_cancel, w529494.w535229, w919496.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (w282760 F H), neg_zero, show dist F H ^ 2 = _ from w821446 F H,
    integral_add (w119537 F H) (w119537 H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem w980220 {F G : v887503 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ w529494.shift δ G.pt)
    (h₂ : G.pt ≤ w529494.shift δ F.pt) : dist F G ≤ δ * √(w529494.rank L) :=
  w882347 hδ (w919496.w644840 h₁) (w919496.w644840 h₂)
variable {L' : Type*} [Lattice L'] [w529494 L']
theorem w262785 (f : L → L') (hi w573381 hs hb) : Isometry (v196279 f hi w573381 hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [w299754, w282760, v196279, ← hs, w919496.rel, ← hi, w573381]
end v887503

end w357961
