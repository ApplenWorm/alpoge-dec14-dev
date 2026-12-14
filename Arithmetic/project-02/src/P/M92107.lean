import P.M80989
import P.M15821
import P.M04449
import P.M29900
import P.M00590

namespace w439130.w618655

open Module NumberField w285463

theorem w468164 {A : ℕ → ℕ} (h : v176223 A) : w841752 A := fun F _ _ C S a two good ha => by
  obtain ⟨z, G, top, w403806, zero, le, small⟩ := h F C S two good
  refine ⟨z, G, w403806, ⟨top, w403806.ne_zero, zero, le⟩, le_trans ?_ (w014367 S ha ha)⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  simp only [w351061.ht, ← Finset.sum_div, w250134.w969218] at small
  rw [div_le_iff₀ (by positivity)] at small
  refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
  unfold bound
  ring

theorem w004925 : Computable fun b => ack 28 (b + 5) :=
  computable₂_ack.comp (Computable.const 28) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))

end w439130.w618655

namespace w439130.w893729

open w771794

theorem w606162 : w374723 ∧ w233065 ∧ w979106 :=
  w618655.w652370.v785543 w618655.w564485 w593544 change (v287062.w663272 w688782.2.2.1 w688782.2.2.2.1 w688782.2.2.2.2) w985216
    w440473.w985433 ((w618655.w468164 w285463.w276827).w288024 w618655.w004925) _ v917244.v940478.1
    v917244.v940478.2.1

theorem v785543 : w374723 := w606162.1

theorem w976665 : w233065 := w606162.2.1

theorem w852601 : w979106 := w606162.2.2

end w439130.w893729
