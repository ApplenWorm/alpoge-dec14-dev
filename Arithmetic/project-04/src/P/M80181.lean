module
public import P.M50496

@[expose] public section

namespace w387988.w875162.w947916

open w351061 Real Module NumberField

namespace w554656

noncomputable def v315995 (L : IntermediateField ℚ v864631) : L →+* ℂ :=
  ((algebraicClosure ℚ ℂ).val.comp L.val).toRingHom

theorem w012928 (L : IntermediateField ℚ v864631) (x : L) :
    v315995 L x = ((x : v864631) : ℂ) := rfl

theorem w666932 {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : K) :
    log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v x) := finsum_nonneg fun _ ↦ posLog_nonneg
  have hw : log⁺ (w x) ≤ (w.mult : ℝ) * log⁺ (w x) :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

end w554656

open w554656 in
theorem w154080 : w554656 := by
  intro L _ x
  have hd : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have w774704 : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
    unfold ht
    field_simp
  rw [w774704, ← posLog_eq_log_max_one (norm_nonneg _), ← w012928,
    ← InfinitePlace.apply (v315995 L) x]
  exact w666932 _ x

end w387988.w875162.w947916
