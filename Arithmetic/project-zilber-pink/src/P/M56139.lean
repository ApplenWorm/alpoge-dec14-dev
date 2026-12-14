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

theorem w445339 (F : v887503 L) : w559117 F F = 0 := by
  have h := w882347 le_rfl (w439325 F le_rfl)
    (w439325 F le_rfl)
  simp only [zero_mul] at h
  exact le_antisymm h (w789930 F F)

theorem w967401 (F G : v887503 L) : w559117 F G = w559117 G F := by
  simp only [w559117, add_comm (w282760 F G _)]

theorem w745713 {F G : v887503 L} (h : w559117 F G = 0) : F = G := by
  have h' := w256936 F G
  rw [h, mul_zero] at h'
  exact v887503.ext (w919496.w015167 (le_antisymm h' (w919496.w678893 _ _)))

theorem w935949 (F G H : v887503 L) : w559117 F H ≤ w559117 F G + w559117 G H := by
  rcases (w789930 F G).eq_or_lt with h₁ | h₁
  · obtain rfl := w745713 h₁.symm
    simp [w445339]
  rcases (w789930 G H).eq_or_lt with h₂ | h₂
  · obtain rfl := w745713 h₂.symm
    simp [w445339]
  exact w838428 F G H h₁ h₂

instance : MetricSpace (v887503 L) where
  dist := w559117
  dist_self := w445339
  dist_comm := w967401
  dist_triangle := w935949
  eq_of_dist_eq_zero := w745713

theorem w299754 (F G : v887503 L) :
    dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (w282760 F G r + w282760 G F r)) := rfl

theorem w254733 (F G : v887503 L) :
    ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (w529494.rank L) ∧
    (∀ r, w282760 F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, w282760 G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  obtain ⟨μ, h⟩ := w361651 F G
  exact ⟨μ, h.mass, h.w888895, h.w188749, h.w821446⟩

theorem w119537 (F G : v887503 L) : IntegrableOn (w282760 F G) (Set.Ioi 0) :=
  w686134 F G

theorem w836243 (F G : v887503 L) : w919496.v560712 F.pt G.pt ≤ √(w529494.rank L) * dist F G :=
  w256936 F G

theorem w383946 : Continuous (w907786 : v887503 L → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √(w529494.rank L)) fun F G => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact (w919496.w318761 _ _).trans (w836243 F G)).continuous

private theorem w392584 (s r : ℝ) (F G : v887503 L) :
    w282760 (F.shift s) (G.shift s) r = w282760 F G r := by
  simp only [w282760, w488223, w529494.w600119 r s, w529494.w413175]

theorem w071193 (s : ℝ) (F G : v887503 L) : dist (F.shift s) (G.shift s) = dist F G := by
  show w559117 _ _ = w559117 _ _
  simp only [w559117, w392584]

theorem w267539 (s : ℝ) (F G : v887503 L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.w907786 - G.w907786) + s ^ 2 * w529494.rank L :=
  w450121 s F G

theorem w704993 (F H : v887503 L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ w529494.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (w529494.shift β F.pt) - val (H.pt ⊓ w529494.shift β F.pt)) := by
  have e : ∀ r, w282760 F H r =
      val (w529494.shift (-r) F.pt) - val (H.pt ⊓ w529494.shift (-r) F.pt) := fun r => by
    rw [w282760, ← w529494.w413175 (-r), w529494.w581254, w919496.rel, inf_comm]
  rw [show dist F H = w559117 F H from rfl, w821446,
    integral_add (w686134 F H) (w686134 H F)]
  simp only [e]
  rw [integral_comp_neg_Ioi (f := fun β => val (w529494.shift β F.pt) -
    val (H.pt ⊓ w529494.shift β F.pt)), neg_zero]
  simp only [w282760, w919496.rel]
  ring

theorem w980220 {F G : v887503 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ w529494.shift δ G.pt)
    (h₂ : G.pt ≤ w529494.shift δ F.pt) : dist F G ≤ δ * √(w529494.rank L) :=
  w882347 hδ (w919496.w644840 h₁) (w919496.w644840 h₂)

variable {L' : Type*} [Lattice L'] [w529494 L']

theorem w262785 (f : L → L') (hi w573381 hs hb) : Isometry (v196279 f hi w573381 hs hb) :=
  Isometry.of_dist_eq fun F G => by
    have e : ∀ (A B : v887503 L) r,
        w282760 (v196279 f hi w573381 hs hb A) (v196279 f hi w573381 hs hb B) r = w282760 A B r := fun A B r => by
      simp only [w282760, v196279, w919496.rel, ← hs, ← hi, w573381]
    show w559117 _ _ = w559117 _ _
    simp only [w559117, e]
end v887503

end w357961
