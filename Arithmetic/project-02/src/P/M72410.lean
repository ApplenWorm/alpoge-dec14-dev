import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w618599 : w245073 := by
  intro T h1 L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb w n e δ κ hw hκ ⟨n1, w570428⟩
  have w482155 := h1 L Ω F t₀ hB X β hg s b hb w hw
  refine ⟨fun j => ?_, fun q hq => ?_⟩
  · have m : κ • e j ∈ X.R w 0 := n1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have := (w570428 (Pi.single j κ)).2
    rw [show ∑ i, (Pi.single j κ : Fin n → Ω) i • e i = κ • e j by simp [Pi.single_apply], w482155 _ m] at this
    refine ⟨m, NNReal.coe_le_coe.mp (this.trans (le_trans ?_ hκ))⟩
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)) (Real.exp_pos _).le
    by_cases h : i = j <;> simp [h, v115716]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (n1 ▸ hq.1)
    rw [Finset.smul_sum]
    refine w656315 _ _ fun i _ => smul_smul κ (a i) (e i) ▸ w872667 ?_ (w173369 ⟨i, rfl⟩)
    have := (le_ciSup (Finite.bddAbove_range fun i => v115716 β.1 (a i)) i).trans (w570428 a).1
    rw [w482155 _ hq.1] at this
    rw [map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (this.trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (NNReal.coe_le_coe.mpr hq.2))) (NNReal.coe_nonneg _)).trans hκ

end w439130.w893729.Loc
