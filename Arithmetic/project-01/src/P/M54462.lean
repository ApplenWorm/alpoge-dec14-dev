module
public import P.M53833

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra w687479 F] {g : ℕ}

private theorem v815630 (K : w872074) {s : w267866} {v : Valuation F ℝ≥0} {t : ℝ≥0} {ω : ⋀[F]^g Ω[F⁄w687479]}
    (h : w596148 s v ω t) (r : w681870.w620455 w687479 {y | v y ≤ 1} ω) : t ≤ 1 := by
  obtain ⟨w573381, T, ψ, hT, e, rfl⟩ := h
  obtain ⟨n, a, f, ha, e'⟩ := r
  have B := ((K.w625828 w687479 F g T).2.2 hT.basis).1
  choose χ hχ _ using fun j => B (v489398 w687479 (a j) (f j))
  have sum : ω = v489398 w687479 (∑ j, χ j) T := by
    rw [e', v489398, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hχ j
  rw [(B ω).unique e sum]
  exact v.map_sum_le fun j _ => (((K.w151989 F s v g).2 _ _ ⟨w573381, T, χ j, hT, hχ j, rfl⟩).2 _ _ (ha j).2 rfl).trans
    (ha j).1

public theorem w148994 : w090489 := by
  intro K F _ _ s g φ x
  refine ⟨fun v t => v815630 K, fun ⟨c, 𝒮, c₀, cover, reg⟩ => ?_⟩
  have alg : IsAlgebraic ℤ c⁻¹ := (IsFractionRing.isAlgebraic_iff ℤ ℚ w687479).2 ((AlgebraicClosure.isAlgebraic ℚ).1 _)
  obtain ⟨n, n₀, hn⟩ := alg.exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 n₀, fun s' => ?_⟩
  have le : s'.v n.natAbs ≤ s'.v c := by
    have : s'.v (n • c⁻¹) ≤ 1 := (Valuation.integer.integers s'.v).mem_of_integral hn.tower_top
    rw [zsmul_eq_mul, map_mul, map_inv₀, mul_inv_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero s'.v).2 c₀)), one_mul] at this
    rcases Int.natAbs_eq n with e | e <;> rw [e] at this <;> simpa using this
  refine (mul_le_mul_left (ENNReal.coe_le_coe.2 le) _).trans ?_
  rw [← (K.w286676 F F s' g φ x).1 c c₀]
  refine iSup₂_le fun v t => iSup_le fun h => ENNReal.coe_le_one_iff.2 (v815630 K h ?_)
  obtain ⟨S, hS, sub⟩ := cover v.valuationSubring
  obtain ⟨n, a, f, ha, e⟩ := reg S hS
  exact ⟨n, a, f, fun j => ⟨sub _ (ha j).1, fun i => sub _ ((ha j).2 i)⟩, e⟩

end w439130.w611278.w561494
