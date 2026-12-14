import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w282724 : w351424 := by
  rintro hE L V _ _ _ _ ζ T o W h ⟨m, rfl⟩ ind hT
  have := h.fin
  have hη : (ζ ^ m) ^ (o + 2) = 1 := by rw [← pow_mul, mul_comm, h.prim.pow_eq_one]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 ind.dfinsupp_lsum_injective)
  let Λ : End L V := DFinsupp.lsum ℕ (fun i => (ζ ^ m) ^ i.val • (W i).subtype) ∘ₗ g
  have hΛ : ∀ i, ∀ v ∈ W i, Λ v = (ζ ^ m) ^ i.val • v := fun i v w573381 => by
    have : g v = DFinsupp.single i ⟨v, w573381⟩ := by simpa using LinearMap.congr_fun hg (DFinsupp.single i ⟨v, w573381⟩)
    simp [Λ, this]
  have key : ∀ v ∈ ⨆ i, W i, Λ v ∈ ⨆ i, W i ∧ Λ (T v) = ζ ^ m • T (Λ v) ∧ (Λ ^ (o + 2)) v = v := fun v w573381 => by
    induction w573381 using Submodule.iSup_induction' with
    | mem i v w573381 =>
      refine ⟨hΛ i v w573381 ▸ Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i w573381), ?_, ?_⟩
      · rw [hΛ _ _ (hT i v w573381), hΛ i v w573381, map_smul, smul_smul, ZMod.val_add, ← pow_eq_pow_mod _ hη,
          show (1 : ZMod (o + 2)).val = 1 from rfl, pow_succ']
      · have : ∀ k : ℕ, (Λ ^ k) v = ((ζ ^ m) ^ i.val) ^ k • v := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', End.mul_apply, ih, map_smul, hΛ i v w573381, smul_smul, pow_succ]
        rw [this, pow_right_comm, hη, one_pow, one_smul]
    | zero => simp
    | add v w _ _ a b => simp only [map_add, smul_add, a.2, b.2, and_self, and_true, add_mem a.1 b.1]
  generalize ⨆ i, W i = U at *
  have step : ∀ j, v490912 ζ T U (j + m) ≤ v490912 ζ T U j := fun j =>
    LinearMap.finrank_le_finrank_of_injective (f := Λ.restrict fun v w573381 => ⟨(key v w573381.1).1,
      End.mem_eigenspace_iff.2 (smul_right_injective V (pow_ne_zero m (h.prim.ne_zero h.pos.ne')) (by
        simp only [← (key v w573381.1).2.1, End.mem_eigenspace_iff.1 w573381.2, map_smul, smul_smul, pow_add, mul_comm]))⟩)
      fun v w e => Subtype.ext (by
        rw [← (key _ v.2.1).2.2, ← (key _ w.2.1).2.2, pow_succ, End.mul_apply, End.mul_apply]
        exact congrArg _ (congrArg Subtype.val e))
  have steps : ∀ i j, v490912 ζ T U (i * m + j) ≤ v490912 ζ T U j := fun i j => by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul, add_right_comm]; exact (step _).trans ih
  have w443008 : ∀ i ∈ range (o + 2), ∀ j, v490912 ζ T U (i * m + j) = v490912 ζ T U j := fun i hi j =>
    (steps i j).antisymm (le_of_eq_of_le (by
      rw [← add_assoc, ← add_mul, Nat.sub_add_cancel (mem_range.1 hi).le, v490912, v490912, pow_add, h.prim.pow_eq_one,
        one_mul]) (steps (o + 2 - i) _))
  have cut : ∀ (f : ℕ → ℝ) n, ∑ j ∈ range (n * m), f j = ∑ i ∈ range n, ∑ a ∈ range m, f (i * m + a) := fun f n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_mul_pos_left h.pos)
  have low : ∑ i ∈ range (o + 2), (i : ℝ) * ((∑ a ∈ range m, (v490912 ζ T U a : ℝ)) / (o + 2)) ≤
      v662275 ((o + 2) * m) ζ T U := by
    rw [v662275, cut]
    refine sum_le_sum fun i hi => ?_
    rw [sum_div, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [w443008 i hi, ← mul_div_assoc, mul_comm, mul_div_assoc, ← mul_div_mul_right _ _ m0.ne']
    push_cast
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg a)
  have s1 := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two (o + 2))
  rw [← (hE L V _ ζ T U h).1, Nat.cast_sum, cut, sum_congr rfl fun i hi => sum_congr rfl fun a _ => by rw [w443008 i hi],
    sum_const, card_range, nsmul_eq_mul]
  push_cast at s1 ⊢
  rw [← sum_mul, eq_div_of_mul_eq two_ne_zero s1] at low
  have s0 : 0 ≤ ∑ a ∈ range m, (v490912 ζ T U a : ℝ) := by positivity
  generalize ∑ a ∈ range m, (v490912 ζ T U a : ℝ) = S at *
  rw [show ((o : ℝ) + 2) * (o + 1) / 2 * (S / (o + 2)) = (o + 1) * S / 2 by field_simp] at low
  linarith [mul_nonneg (Nat.cast_nonneg o) s0]

end w439130.w902588.w526801
