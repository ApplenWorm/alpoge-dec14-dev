module
public import P.M01690
public import Q.M85062
public import Q.M63779
import P.M34780

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

theorem w019377 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ),
      r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ w516496 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := w548559.w019377 2 3
  refine ⟨c + 2, fun l => (hc l).imp fun m hm p _ K _ _ _ r T hr hT => ?_⟩
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨P, hP⟩ :=
    hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (w295993.w195560 (WittVector p K))
  obtain ⟨Q, rfl⟩ := w295993.w017704 hP.supp
  refine ⟨Q, fun h0 => hP.ne (by simp [h0]), w299747.2 ⟨fun i => w606670.2 fun a ha => ?_,
    fun v e he w270717 => w201001.2 fun I a ha => ?_⟩⟩
  ·
    have w974735 := hP.up 0 i
    rw [show w295993.w195560 (WittVector p K) 0 = 1 from rfl, w548559.v834731, w548559.w323136] at w974735
    have hinj : Function.Injective fun w : v973332 (w158898 2 (m + 1)) => w.1 := Subtype.val_injective
    have hw := (Nat.cast_le (α := ℝ)).2
      (w974735 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha))
    push_cast at hw
    rw [w295993.w821036, div_le_iff₀ w527694]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg T) w527694.le]
  ·
    have hx := w295993.w053200 hP v (Nat.not_dvd_of_pos_of_lt he (w270717.trans_lt hr)) I ha
    have hx' := (Nat.cast_le (α := ℝ)).2 (tsub_le_iff_right.1 (tsub_le_iff_right.1 hx))
    push_cast at hx'
    have hc0 : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg T) w527694.le)
        (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    have hwt : ((e : ℝ) + m + 1) * ((w295993.wt p I : ℝ) / (p : ℝ) ^ m) * (p : ℝ) ^ m =
        ((e : ℝ) + m + 1) * (w295993.wt p I : ℝ) := by field_simp
    rw [Set.mem_ofPred_eq, w295993.w846341, le_div_iff₀ w527694]
    push_cast
    nlinarith

end w357961.w560388.w846893
