import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w153232 : w001544 := by
  intro cl hm hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd n μ hn hμ
  obtain ⟨hl, hch⟩ := hm.chains L Ω F t ht hg X b S M hM hB β hβ
  obtain ⟨w107972, hcusp, hgen, -⟩ := hm.skel L S
  have w925635 : β ∈ S.v259673 := (Finset.mem_filter.1 hβ).1
  have w313712 : ∀ P : w877358 L (S.K β.1), ⟨β.1, P⟩ ∈ S.v259673 → P = β.2 := by
    intro P hP
    have w573381 : S.val β.1 = 1 := by
      have := w107972 β.1
      rw [hd, h1] at this
      omega
    have := Finset.card_le_one.1 w573381.le ⟨β.1, P⟩ (Finset.mem_filter.2 ⟨hP, rfl⟩) β (Finset.mem_filter.2 ⟨w925635, rfl⟩)
    exact eq_of_heq (Sigma.mk.inj (this.trans (Sigma.eta β).symm)).2
  refine ⟨n • (S.X β.1).K + Finsupp.single β.2 (n + ⌊w553964 μ / M.v113546 β⌋), ?_, fun q hq w573381 hle => ?_⟩
  · rw [w763942, w706039, w221478, cl.w350606, h1]
    push_cast
    have := (le_div_iff₀ hl).1 (Int.floor_le (w553964 μ / M.v113546 β))
    linarith
  · obtain ⟨hreg, -, hc⟩ := hch n hn q hq w573381
    have red := (hR L Ω F t ht hg X b S M hM).2 n β.1
    have w713276 : M.w785338 X n q β.1 ≠ 0 := (red.2.2.1 q w573381.le).2 w573381
    have hpos : w460837 X n b.1 q ≠ 0 := fun h0 => by
      have := (red.2.2.2.1 hn).2 q hq
      rw [w573381, h0] at this
      simp at this
    have h2 := w847496 hle
    rw [w309752 hμ hpos] at h2
    rw [cl.w335429]
    intro P
    by_cases hP : P = β.2
    · subst hP
      right
      have h3 : -β.2.v121985 (M.w785338 X n q β.1 * S.gen β ^ n) ≤ ⌊w553964 μ / M.v113546 β⌋ := by
        rw [Int.le_floor, le_div_iff₀ hl]
        push_cast
        linarith
      rw [cl.w633397 _ _ _ _ _ w713276 (zpow_ne_zero _ (hgen β).1), w877358.w674486 _ cl.w633397 (hgen β).1, (hgen β).2,
        hcusp, if_pos w925635] at h3
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
      linarith
    · have := hreg P fun h => hP (w313712 P h)
      simpa [Finsupp.single_apply, Ne.symm hP] using this

end w439130.w902588.v878938
