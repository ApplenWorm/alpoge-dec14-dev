import P.M20203
import P.M49711

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w778759 : w317058 := by
  intro G w833363 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.w482450
  have hV := hM.tow398337
  obtain ⟨w629876, w693794, w487900, -⟩ := w833363 L Ω F t hB X b S M hM β
  have A : ∀ ξ, M.w698470 b.1 β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 := fun ξ h => by
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hV.ext, w487900]; exact h.1), w487900]
  refine ⟨fun ξ h => ⟨A ξ h, (hV.w511416 (A ξ h).le w487900.le).mpr ?_, fun hβ => ?_⟩, fun hβ x hx => ?_, fun a ha => ?_⟩
  · rw [sub_sub_cancel_left, Valuation.map_neg, hV.ext]
    exact h.1
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hV.ext]; exact h.2 hβ), hV.ext]
  · refine (x.v385516 hC (fun h => by simp [h] at w487900) ((hM.par β).1.1 x hx)).mp fun h => ?_
    simpa [h] using (w629876 x hx).1.2 hβ
  let Z := (hC.w907986 Ω F a ha).toFinset.filter (M.Over · β)
  let m : Ω →₀ ℤ := ∑ y ∈ Z, Finsupp.single (y.val (M.par β)) (y.v121985 a)
  have m1 : ∀ ξ ∈ m.support, M.w698470 b.1 β ξ := fun ξ hξ => by
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hξ)
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ (w629876 y (Finset.mem_filter.mp hy).2).1
  refine ⟨m, m1, fun x hx => ?_⟩
  have w066881 : x.v121985 a = m (x.val (M.par β)) := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x, Finsupp.single_eq_same]
    · exact fun y hy w713276 => Finsupp.single_eq_of_ne fun h =>
        w713276 ((w693794 _ (w629876 x hx).1).unique ⟨(Finset.mem_filter.mp hy).2, h.symm⟩ ⟨hx, rfl⟩)
    · intro h
      rw [Finsupp.single_eq_same]
      simpa [Z, hx] using h
  have B : ∀ s ⊆ m.support, x.v121985 (∏ ξ ∈ s, (M.par β - algebraMap Ω F ξ) ^ m ξ) =
      ∑ ξ ∈ s, if x.val (M.par β) = ξ then m ξ else 0 := by
    have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using A ξ (m1 ξ hξ)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using x.v976526 hC.w633397
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      have d1 := d0 ξ (hs (Finset.mem_insert_self ξ s))
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, hC.w633397 _ _ x _ _ (zpow_ne_zero _ d1)
        (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (d0 η (hs' hη))), ih hs', x.w674486 hC.w633397 d1]
      congr 1
      split_ifs with h
      · rw [← h, (w629876 x hx).2, mul_one]
      · have r1 := (hM.par β).1.1 x hx
        have r2 := x.w133803 hC.w041664 ξ
        rw [(x.v385516 hC d1 (x.w305260 hC.w633397 hC.w252861 r1 r2)).mp, mul_zero]
        rwa [x.v701206 hC r1 r2, x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526, sub_ne_zero]
  refine ⟨w066881, (B _ subset_rfl).trans ?_⟩
  rw [Finset.sum_ite_eq, w066881]
  split_ifs with h
  exacts [rfl, (Finsupp.notMem_support_iff.mp h).symm]

end w439130.w902588.v349236
