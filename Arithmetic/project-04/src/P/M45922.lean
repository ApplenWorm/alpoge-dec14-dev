import P.M61470
import P.M84011

set_option autoImplicit false
noncomputable section
namespace w258468.w705288.C
open IntermediateField Set Module Submodule Filter

theorem w102136 (w177010 : w258468.C.w310173) (w075181 : w803620.w230998) : w258468.C.w108477 := by
  intro k K _ _ _ _ fg g n e U τ w145921 _ g1 t0 w464246 h
  refine v113546 w075181 (c := 2 ^ (2 * (n + 2) ^ 2)) (by positivity) t0 w464246 h (fun F _ _ _ _ d w807418 g e d0 => ?_) n k le_rfl g e 1 0 1 0 one_pos one_pos le_rfl
    ((w075181 k k K _ _).1 (by rw [pow_zero]; exact one_ne_zero)) (by simp) (fun i _ _ => ?_) fun z => (z rfl).elim
  · have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have f1 : w803620.v021549 F K := by
      obtain ⟨s, hs⟩ := fg
      have : (⊤ : IntermediateField k K) ≤ (adjoin F (s : Set K)).restrictScalars k := hs.ge.trans (adjoin_le_iff.2 (subset_adjoin F _))
      exact ⟨s, eq_top_iff.2 fun x _ => this IntermediateField.mem_top⟩
    have f2 : (span F (U : Set K)).FG := by
      obtain ⟨s, rfl⟩ := w145921
      exact ⟨s, (span_span_of_tower k F _).symm⟩
    obtain ⟨F', ne, g', j, w271445, T, w744651, j', w630743, N, cn, b, l⟩ := w177010 F K f1 g d e d0 _ f2 (w803620.w110002.w390438 g1 subset_span)
    have w917840 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 w271445.ne'
    refine ⟨F', ne, g', j, w271445, T / j, by positivity, ?_, j * j', Nat.mul_pos w271445 w630743, N, Nat.pos_of_ne_zero fun z => (Nat.mul_pos w744651 w630743).not_ge (l.trans_eq (by rw [z, mul_zero])), b, ?_⟩
    · rintro E q t _ i0 ⟨i, rfl⟩
      have a := cn E q t i (Nat.pos_of_mul_pos_left i0)
      rw [← pow_mul, w066715, w803620.v857391, span_span_of_tower] at a
      rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ w917840, w803620.v857391, w803620.v857391]
      exact_mod_cast a
    · rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ w917840]
      exact_mod_cast l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  · rw [Finset.Ico_self, Finset.prod_empty, one_mul, w803620.v857391, span_eq]
end w258468.w705288.C
