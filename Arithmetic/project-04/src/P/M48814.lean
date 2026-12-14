import P.M19671
import P.M51270

set_option autoImplicit false
noncomputable section
namespace w258468.w864412
open MvPolynomial

theorem v056009 (w269440 : w803620.w866873) : w258468.w518433 := by
  intro k K _ _ _ _ fg σ _ _ ι κ _ _ x y x1 tb e O b ⟨w277002, w726451, u, i, d, hu⟩
  have o := (w269440 k K fg σ O u i d).1.2
  refine ⟨o, fun τ δ P ⟨p1, p2⟩ => le_antisymm (Finset.sup_le fun α m => ?_) ?_⟩
  · rw [w445233, coeff_map]
    exact w236842 o ((Finset.le_sup (f := fun α => (P.coeff α).totalDegree) (support_map_subset _ _ m)).trans p2.le)
  · obtain ⟨α, m, s⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 fun z : P = 0 =>
      not_isUnit_zero (p1 0 fun α => by simp [z])) fun α => (P.coeff α).totalDegree
    obtain ⟨β, l⟩ := top w269440 fg x1 tb e w277002 w726451 d hu (p := fun α => P.coeff α) p1 (mem_support_iff.1 m)
    have c : (w445233 y P).coeff β = aeval y (P.coeff β) := coeff_map _ _ _
    rw [← s, p2, ← c] at l
    refine l.trans (Finset.le_sup (f := fun α => O.valuation ((w445233 y P).coeff α)) (mem_support_iff.2 fun z => ?_))
    rw [z, map_zero] at l
    exact (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) δ).not_ge l

end w258468.w864412
