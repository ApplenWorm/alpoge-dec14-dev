import Mathlib
import P.M33870
import P.M20871
import P.M51919

namespace v648205.w538264.w107924.w568910

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w162169 {V A : Type*} [CommGroup V] [CommGroup A] [Finite A] (n : ℕ)
    (f : V →* A) (C : Subgroup V) (hC : f.ker ≤ C) :
    ((powMonoidHom n : V →* V).range ⊔ C).index ≠ 0 ∧
      ((powMonoidHom n : V →* V).range ⊔ C).index ≤ Nat.card {a : A // a ^ n = 1} := by
  classical
  let g : f.range →* f.range := powMonoidHom n
  have hPK : (powMonoidHom n : V →* V).range ⊔ f.ker = g.range.comap f.rangeRestrict := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨w, rfl⟩
        exact ⟨f.rangeRestrict w, by simp [g]⟩
      · intro y hy
        refine ⟨1, ?_⟩
        apply Subtype.ext
        simp only [g, map_one, OneMemClass.coe_one, MonoidHom.coe_rangeRestrict]
        exact ((MonoidHom.mem_ker).mp hy).symm
    · intro y hy
      obtain ⟨b, hb⟩ := hy
      obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective b
      have hy' : y = w ^ n * ((w ^ n)⁻¹ * y) := (mul_inv_cancel_left _ _).symm
      rw [hy']
      refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨w, rfl⟩) (Subgroup.mem_sup_right ?_)
      have h1 := congrArg Subtype.val hb
      simp only [g, powMonoidHom_apply, SubgroupClass.coe_pow, MonoidHom.coe_rangeRestrict] at h1
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, h1, inv_mul_cancel]
  have hidx : ((powMonoidHom n : V →* V).range ⊔ f.ker).index = Nat.card g.ker := by
    rw [hPK, Subgroup.index_comap_of_surjective _ f.rangeRestrict_surjective]
    have h1 := Subgroup.card_mul_index g.range
    have h3 := Subgroup.card_mul_index g.ker
    rw [Subgroup.index_ker] at h3
    have hpos : 0 < Nat.card g.range := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans (h3.symm.trans (mul_comm _ _)))
  have w441061 : Nat.card g.ker ≤ Nat.card {a : A // a ^ n = 1} := by
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1.1, ?_⟩) ?_
    · have h := congrArg Subtype.val ((MonoidHom.mem_ker).mp x.2)
      simpa [g] using h
    · intro x y hxy
      have h := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext h)
  have hpos : ((powMonoidHom n : V →* V).range ⊔ f.ker).index ≠ 0 := by
    rw [hidx]; exact Nat.card_pos.ne'
  have hdvd : ((powMonoidHom n : V →* V).range ⊔ C).index ∣
      ((powMonoidHom n : V →* V).range ⊔ f.ker).index :=
    Subgroup.index_dvd_of_le (sup_le_sup_left hC _)
  refine ⟨fun h => hpos ?_, (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd).trans (hidx ▸ w441061)⟩
  rw [h] at hdvd
  exact zero_dvd_iff.mp hdvd

end

end v648205.w538264.w107924.w568910
