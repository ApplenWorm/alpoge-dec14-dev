module

public import P.M82324

@[expose] public section

namespace w387988

open WeierstrassCurve

private theorem w205340 {A : Type*} [AddCommGroup A] [DecidableEq A] {p : ℕ}
    {T T' : A} (hT : addOrderOf T = p) (hT' : addOrderOf T' = p)
    (h : T' ∈ AddSubgroup.zmultiples T) :
    (Finset.Ico 1 p).image (· • T') = (Finset.Ico 1 p).image (· • T) := by
  rcases p.eq_zero_or_pos with rfl | hp
  · simp
  have hfin : IsOfFinAddOrder T := addOrderOf_pos_iff.mp (hT ▸ hp)
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (hfin.mem_zmultiples_iff_mem_range_addOrderOf.mp h)
  have hinj (S : A) (hS : addOrderOf S = p) : Set.InjOn (· • S) (Finset.Ico 1 p) :=
    (nsmul_injOn_Iio_addOrderOf (x := S)).mono fun k hk => hS ▸ (Finset.mem_Ico.mp hk).2
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w578897, hkp⟩ := Finset.mem_Ico.mp hk
    refine Finset.mem_image.mpr ⟨k * n % p, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_,
      Nat.mod_lt _ hp⟩, ?_⟩
    · intro h0
      have : addOrderOf (n • T) ∣ k := by
        rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_smul, ← mod_addOrderOf_nsmul, hT, h0,
          zero_smul]
      exact absurd (Nat.le_of_dvd w578897 this) (by omega)
    · rw [← hT, mod_addOrderOf_nsmul, smul_smul]
  · rw [Finset.card_image_of_injOn (hinj _ hT), Finset.card_image_of_injOn (hinj _ hT')]

theorem w094096 : w684709 := by
  classical
  intro K _ W p T T' _ hT hT' h
  have hinj (S : W.toAffine.Point) (hS : addOrderOf S = p) :
      Set.InjOn (· • S) (Finset.Ico 1 p) :=
    (nsmul_injOn_Iio_addOrderOf (x := S)).mono fun k hk => hS ▸ (Finset.mem_Ico.mp hk).2
  have w728137 (S : W.toAffine.Point) (hS : addOrderOf S = p) :
      ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • S).xRep 0) =
        ∏ x ∈ (Finset.Ico 1 p).image (· • S), w526547 W (x.xRep 0) :=
    (Finset.prod_image (f := fun x => w526547 W (x.xRep 0)) (hinj S hS)).symm
  rw [w546650, w546650, w728137 T' hT', w728137 T hT, w205340 hT hT' h]

end w387988
