module

public import P.M17400
public import P.M71121
public import P.M18613
public import P.M81457
import P.M99356
import P.M62790

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem w209440.w787356 (P : w209440 p M) : P.v821188.v463997 = P.c.z.v463997 + ∑ j, ∑ a, (P.z j a).v463997 :=
  w065490.w787356 P P.w576415
theorem w209440.w333477 (P : w209440 p M) : ∑ j, (P.w006783 j).v463997 + ∑ a, ∑ b, (P.w479898 a b).v463997 =
    (p + 1) * (P.c.z.v463997 + ∑ j, ∑ a, (P.z j a).v463997) := w065490.w333477 P
theorem w209440.v655071 (P : w209440 p M) : ∑ j, w225675 (P.w006783 j) ^ 2 + ∑ a, ∑ b, w225675 (P.w479898 a b) ^ 2 -
    p * (w225675 P.c.z ^ 2 + ∑ j, ∑ a, w225675 (P.z j a) ^ 2) ≤ w225675 P.v821188 ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.v388482.and P.v645221).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.w787356
  have hP := P.w333477
  simp only [w418327, w287016, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.w479898 a b).v463997 =
      (p + 1) * (P.c.z.v463997 + ∑ j, ∑ a, (P.z j a).v463997) - ∑ j, (P.w006783 j).v463997 := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem w284285 (f : ℕ) (c : v174840 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((w143928.v254319 K p).Q f)⁻¹ • c.z
    let w378399 : M.F := ((w143928.v254319 K p).Q f)⁻¹ • c.z'
    ∑ j, w225675 (v090231 p (w977391 p K) (w786367 z₀ z j)) ^ 2 + ∑ a, ∑ b, w225675 (v090231 p (w977391 p K) (w159905 z a b)) ^ 2 -
        p * (w225675 z₀ ^ 2 + ∑ j, ∑ a, w225675 (z j a) ^ 2) ≤
      w225675 (w926984 p (w977391 p K) (w252820 p fun j => (v090231 p (w977391 p K) (w786367 z₀ z j)).w467236 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • w378399) ^ 2 := w065490.w047773 w209440.v655071 w209440.w576415 f c z s
end w357961.w080701
