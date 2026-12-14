import P.M51435
import P.M16367
import P.M25626
import P.M43236
import P.M06570
import P.M12546
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425
open w955610 (v343061)
variable {κ : Type} [Field κ]

theorem w153391 : w001494 := fun w073250 w236196 κ _ _ _ f d2 T O E w942729 hE w864189 w951349 hT => by
  classical
  have cp : ∀ i j, i ≠ j → IsRelPrime ((f.pow i).pull E) ((f.pow j).pull E) := fun i j ne => by
    wlog l : i < j generalizing i j
    · exact (this j i ne.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc, w469834]
    exact (w073250.1 κ 2 _).2 _ _ (hE.irreducible.isRelPrime_iff_not_dvd.2 fun h => w951349 ⟨w864189, fun E' _ d =>
      ⟨E, 0, ⟨hE, w864189, k + 1, k.succ_pos, h⟩, by rwa [v838904.w297655, v838904.w264874]⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H, H = fun i : Fin 4 => (f.pow i).pull E ^ f.d ^ (3 - i : ℕ) := ⟨_, rfl⟩
  have H0 : ∀ i, H i ≠ 0 := fun i => hH ▸ pow_ne_zero _ ((f.pow i).w047498 w864189).1.1
  have H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j) := fun i j ne => hH ▸ (cp i j (Fin.val_ne_of_ne ne)).pow
  have H2 : ∀ i, ¬ IsUnit (H i) := fun i u => by
    have := (isUnit_iff_totalDegree_of_isReduced.1 ((isUnit_pow_iff (pow_pos f.d_pos _).ne').1 (hH ▸ u :))).2
    rw [((f.pow i).w047498 w864189).2, mul_eq_zero, or_iff_right (f.pow i).d_pos.ne', totalDegree_eq_zero_iff_eq_C] at this
    exact hE.not_unit (this ▸ (Ne.isUnit fun z => hE.ne_zero (this.trans (by simp [z]))).map C)
  have hh : ∀ i, (H i).IsHomogeneous (f.d ^ 3 * E.totalDegree) := fun i => by
    have := ((f.pow i).w295335 w864189.2).pow (f.d ^ (3 - i : ℕ))
    rwa [f.w302535, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2), ← congrFun hH i] at this
  have hG : ∀ i, H i ∣ (∏ i ∈ Finset.range 4, (f.pow i).pull E) ^ f.d ^ 3 := fun i => by
    rw [congrFun hH i]
    exact (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => (f.pow i).pull E) (Finset.mem_range.2 i.2)) _).trans
      (pow_dvd_pow _ (Nat.pow_le_pow_right f.d_pos (Nat.sub_le _ _)))
  obtain ⟨m, A, B, hA, hB, w858269, w736026, w173738⟩ := w136836 w942729 hh H0 H1 H2 hG fun A n h => hT A (f.d ^ 3 * n) 4 (by rwa [pow_mul])
  have inj := IsFractionRing.injective (w704041 κ 2) (w196953 κ)
  have w753228 : Transcendental κ (v099498 A B) := fun h => by
    obtain ⟨a, z⟩ := w877573 h
    refine w173738 a (inj ?_)
    rw [map_mul]
    exact ((eq_div_iff ((map_ne_zero_iff _ inj).2 w858269)).1 ((IsScalarTower.algebraMap_apply κ (w704041 κ 2) (w196953 κ) a).symm.trans z)).symm
  have w316332 : w669257 κ ≤ adjoin κ (v343061 fun i : Fin (2 + 1) => algebraMap (w704041 κ 2) (w196953 κ) (X i)) :=
    adjoin.mono κ _ _ fun a ⟨i, h⟩ => ⟨i.1, i.2, h.symm⟩
  exact w034817 (AlgebraicClosure (w196953 κ)) w073250 w236196 d2 hA hB w753228 (w587731 (IsScalarTower.toAlgHom κ (w196953 κ) (AlgebraicClosure (w196953 κ)))
    (w479827 w942729.lt w942729.w884758 (fun a m => w188884 _ a fun i => w316332 (m i)) w736026 (w942729.pull _ _ w736026) w753228))

theorem w971271 : w335358 := w528413 w311436

end w901613.w546555
