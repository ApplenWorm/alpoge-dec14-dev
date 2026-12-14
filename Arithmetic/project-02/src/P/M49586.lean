import P.M82316
import P.M32220

namespace w439130.w902588.w984841

open Module
open scoped NNReal Classical

private theorem v767216 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (cl : w325526)
    (P : w877358 k F) : P.val 0 = 0 := (P.v089108 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem w481346 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    {P : w877358 k F} {a : F} (h : P.v121985 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.v511322

theorem w803392 : w998946 := by
  intro cl hK hC hS hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β a hT hβ w721173 huniq
  have K := hK L Ω F b S V hb hV
  have w151962 := hC L Ω F b S V hb hV f hT.full
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have first : ∀ β', V.w993481 Ω f β β' → S.w091031 β' = V.v276258 Ω β' (X.x - algebraMap Ω F a) - 1 := by
    intro γ hγ
    obtain ⟨π, hπ, hz⟩ := hT.vert γ.1
    have hr : algebraMap Ω F (π.2 - π.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 hπ).2.2.symm
    obtain ⟨c, hc⟩ := K.scale γ.1 _ ht
    have e : c • (X.x - algebraMap Ω F a) = (c * (π.2 - π.1)) • V.z γ.1 + algebraMap Ω F (c * (π.1 - a)) := by
      rw [hz, w739387]
      simp only [Algebra.smul_def, map_mul]
      field_simp
      simp only [map_sub]
      ring
    have w713276 := w721173 γ hγ
    rw [K.w697669 γ _ c hc, e] at w713276 ⊢
    rw [e] at hc
    generalize c * (π.2 - π.1) = u at hc w713276
    generalize c * (π.1 - a) = w at hc w713276
    have huw : b u ≤ 1 ∧ b w ≤ 1 := by
      by_cases hu : u = 0
      · rw [hu, zero_smul, zero_add, hV.ext] at hc
        simp [hu, hc]
      · have e' : u • V.z γ.1 + algebraMap Ω F w = u • (V.z γ.1 - algebraMap Ω F (-(w / u))) := by
          have : algebraMap Ω F u ≠ 0 := by simpa using hu
          simp only [Algebra.smul_def, map_neg, map_div₀]
          field_simp
          ring
        have hbu : b u ≠ 0 := by simpa using hu
        rw [e', K.smul, (K.w764543 γ.1 _).2, Valuation.map_neg, map_div₀, mul_max_of_nonneg _ _ zero_le, mul_one,
          mul_div_cancel₀ _ hbu] at hc
        exact max_le_iff.1 hc.le
    obtain ⟨u', hu'⟩ := hb.residue _ huw.1
    obtain ⟨w', hw'⟩ := hb.residue _ huw.2
    have h1 := (hV.frame γ.1).1
    rw [hV.w315292 _ _ _ (by rw [K.smul]; exact mul_le_one' huw.1 h1) (by rw [hV.ext]; exact huw.2),
      K.w048352 _ _ _ _ hu' h1, K.const _ _ _ hw', (hV.frame γ.1).2] at w713276 ⊢
    refine (hD L _ (S.X γ.1) γ.2).2.2 u' w' (fun h => w713276 ?_) w713276
    rw [h, zero_smul, zero_add]
    by_cases hw : w' = 0
    · rw [hw, map_zero, γ.2.v511322]
    · exact cl.w041664 _ _ _ _ hw
  refine ⟨first, ?_⟩
  have slope := hS L Ω F b S V hb hV f β _ hT.full hβ ht
  have fin := w569164 cl (V.w056596 b f β) ht
  have up : ∀ y, V.w056596 b f β y → y.v121985 (X.x - algebraMap Ω F a) = 0 → X.K y = 0 := fun y hy h0 => by
    by_contra w713276
    have hreg : y.v494659 0 X.x := by
      simpa using cl.w252861 _ _ y 0 _ _ (Or.inr h0.ge) (y.w133803 cl.w041664 a)
    have := y.w424189 cl hreg
    rw [huniq y hy hreg (hT.w444202 y hreg w713276), y.w428718 ht] at this
    omega
  have e1 : fin.toFinset.filter (V.w056596 b f β) = fin.toFinset := Finset.filter_true_of_mem fun y hy => by
    simpa using (fin.mem_toFinset.1 hy).1
  have e2 : (w151962.fin β).toFinset.filter (V.w993481 Ω f β) = (w151962.fin β).toFinset :=
    Finset.filter_true_of_mem fun y hy => (w151962.fin β).mem_toFinset.1 hy
  rw [w171112 _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, h'⟩,
    w171112 (V.w993481 Ω f β) _ _ fun y h _ => (w151962.fin β).mem_toFinset.2 h, e1, e2] at slope
  rw [w815563.up, w815563.v105279, w815563.o097893,
    w171112 _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, fun h0 => h' (up y h h0)⟩,
    w171112 (V.w993481 Ω f β) _ _ fun y h _ => (w151962.fin β).mem_toFinset.2 h, e1, e2,
    Set.ncard_eq_toFinset_card _ fin, Set.ncard_eq_toFinset_card _ (w151962.fin β),
    Finset.sum_congr rfl fun γ hγ => first γ ((w151962.fin β).mem_toFinset.1 hγ),
    Finset.sum_congr rfl (g := fun y => y.v121985 (X.x - algebraMap Ω F a) - 1) fun y hy => ?_]
  · simp only [Finset.sum_sub_distrib, slope, Finset.sum_const, nsmul_one]
    ring
  · have := (hD Ω F X y).2.2 1 (-a) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at this
    exact this (fin.mem_toFinset.1 hy).2

end w439130.w902588.w984841
