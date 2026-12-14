import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w798503.v301926 {L V ι : Type} [Field L] [AddCommGroup V] [Module L V] [Fintype ι] {W : ι → Submodule L V}
    (h : iSupIndep W) [∀ i, Module.Finite L (W i)] : finrank L ↥(⨆ i, W i) = ∑ i, finrank L (W i) := by
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj h.dfinsupp_lsum_injective]
  exact finrank_directSum L _

open Function in
theorem w415053 : w859135 := by
  intro hE _ hO L V ι _ _ _ _ e ζ T W σ h hσ ind hT
  have := h.fin
  have fin : ∀ U ≤ ⨆ i, W i, Module.Finite L U := fun U hU => Submodule.finiteDimensional_of_le hU
  have := fun i => fin _ (le_iSup W i)
  have rep : ∀ U ≤ ⨆ i, W i, (∀ v ∈ U, T v ∈ U) → w710721 e ζ T U := fun U hU h' =>
    ⟨h.pos, h.prim, fin U hU, h', fun v w573381 => h.pow v (hU w573381)⟩
  have sup : ∀ A B C : Submodule L V, Disjoint A B → A ≤ C → B ≤ C → C ≤ ⨆ i, W i →
      v662275 e ζ T A + v662275 e ζ T B ≤ v662275 e ζ T C := fun A B C d a b c => by
    have := fin _ c
    have := fin _ (a.trans c)
    have := fin _ (b.trans c)
    rw [v662275, v662275, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← add_mul, ← Nat.cast_add, v490912, v490912, ← Submodule.finrank_sup_add_finrank_inf_eq,
      (d.mono inf_le_left inf_le_left).eq_bot, finrank_bot, add_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Submodule.finrank_mono
      (sup_le (inf_le_inf_right _ a) (inf_le_inf_right _ b)))) (by positivity)
  have pp : ∀ i, IsPeriodicPt σ e i := fun i => by rw [IsPeriodicPt, ← Equiv.Perm.coe_pow, hσ]; rfl
  let w : ι → ℝ := fun i => if σ i = i then v662275 e ζ T (W i) else finrank L (W i) / 4
  have main : ∀ s : Finset ι, (∀ i, σ i ∈ s ↔ i ∈ s) → ∑ i ∈ s, w i ≤ v662275 e ζ T (⨆ i ∈ s, W i) := fun s => by
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · rw [sum_empty, v662275]
        positivity
      obtain ⟨O, w983405, w273997, w254642, w130405⟩ : ∃ O : Finset ι, y ∈ O ∧ O ⊆ s ∧ (∀ i, σ i ∈ O ↔ i ∈ O) ∧
          ∑ i ∈ O, w i ≤ v662275 e ζ T (⨆ i ∈ O, W i) := by
        by_cases hf : σ y = y
        · exact ⟨{y}, mem_singleton_self y, singleton_subset_iff.2 hy, fun i => by
            rw [mem_singleton, mem_singleton, ← σ.injective.eq_iff (a := i), hf], by simp [w, hf]⟩
        obtain ⟨o, ho⟩ : ∃ o, minimalPeriod σ y = o + 2 := ⟨minimalPeriod σ y - 2, by
          have := (pp y).minimalPeriod_pos h.pos
          have := mt minimalPeriod_eq_one_iff_isFixedPt.1 hf
          omega⟩
        let c : ZMod (o + 2) → ι := fun k => σ^[k.val] y
        have ci : Injective c := fun k l e => ZMod.val_injective _
          (iterate_injOn_Iio_minimalPeriod (k.val_lt.trans_eq ho.symm) (l.val_lt.trans_eq ho.symm) e)
        have cs : ∀ k, c (k + 1) = σ (c k) := fun k => by
          have := iterate_mod_minimalPeriod_eq (f := σ) (x := y) (n := k.val + 1)
          rw [ho, iterate_succ_apply'] at this
          simp only [c]
          rwa [ZMod.val_add, show (1 : ZMod (o + 2)).val = 1 from rfl]
        have T1 : ∀ k, ∀ v ∈ W (c k), T v ∈ W (c (k + 1)) := fun k v w573381 => cs k ▸ hT _ v w573381
        have := hO L V e ζ T o (fun k => W (c k)) (rep _ (iSup_le fun k => le_iSup W _) fun v w573381 =>
          (iSup_le fun k v w573381 => Submodule.mem_iSup_of_mem (k + 1) (T1 k v w573381) :
            _ ≤ (⨆ k, W (c k)).comap T) w573381) (ho ▸ (pp y).minimalPeriod_dvd) (ind.comp ci) T1
        refine ⟨univ.image c, mem_image.2 ⟨0, mem_univ _, rfl⟩, image_subset_iff.2 fun k _ => ?_, fun i => ?_, ?_⟩
        · exact Function.Iterate.rec (· ∈ s) hy (fun i => (hs i).2) _
        · simp only [mem_image, mem_univ, true_and]
          exact ⟨fun ⟨k, e⟩ => ⟨k - 1, σ.injective (by rw [← cs, sub_add_cancel, e])⟩,
            fun ⟨k, e⟩ => ⟨k + 1, by rw [cs, e]⟩⟩
        · rw [w798503.v301926 (W := fun k => W (c k)) (ind.comp ci), Nat.cast_sum] at this
          rw [sum_image ci.injOn, iSup_finset_image, sum_congr rfl fun k _ => if_neg fun e =>
            Nat.one_ne_zero (congrArg ZMod.val (add_eq_left.1 (ci ((cs k).trans e)))), ← sum_div]
          simp only [mem_univ, iSup_true]
          linarith
      rw [← sum_sdiff w273997]
      refine (add_le_add (ih _ (sdiff_ssubset w273997 ⟨y, w983405⟩) fun i => by rw [mem_sdiff, mem_sdiff, hs, w254642]) w130405).trans
        (sup _ _ _ ?_ (biSup_mono fun i hi => (mem_sdiff.1 hi).1) (biSup_mono w273997) (iSup₂_le_iSup _ _))
      exact ind.disjoint_biSup_biSup (s := ((s \ O : Finset ι) : Set ι)) (t := O) (disjoint_coe.2 sdiff_disjoint)
  have m1 := main univ (by simp)
  simp only [mem_univ, iSup_true, w, sum_ite, ← sum_div] at m1
  have mv : ∀ U, w710721 e ζ T U → w754151 e ζ T U = finrank L U - v490912 ζ T U 0 := fun U hU => by
    rw [← (hE L V e ζ T U hU).1, range_eq_Ico, sum_eq_sum_Ico_succ_bot h.pos, w754151]
    simp
  refine ⟨_, (add_sub_cancel _ _).symm, ?_, by linarith⟩
  have w066881 : ∑ i with σ i = i, (v490912 ζ T (W i) 0 : ℝ) ≤ v490912 ζ T (⨆ i, W i) 0 := by
    rw [← Nat.cast_sum, Nat.cast_le]
    exact (sum_le_sum_of_subset (subset_univ _)).trans (le_of_eq_of_le
      (w798503.v301926 (W := fun i => W i ⊓ T.eigenspace (ζ ^ 0)) (ind.mono fun _ => inf_le_left)).symm
      (Submodule.finrank_mono (iSup_le fun i => inf_le_inf_right _ (le_iSup W i))))
  rw [mv _ h, sum_congr (s₁ := univ.filter fun i => σ i = i) rfl fun i hi =>
    mv _ (rep _ (le_iSup W i) fun v w573381 => (mem_filter.1 hi).2 ▸ hT i v w573381), sum_sub_distrib,
    w798503.v301926 ind, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ fun i => σ i = i]
  linarith

end w439130.w902588.w526801
