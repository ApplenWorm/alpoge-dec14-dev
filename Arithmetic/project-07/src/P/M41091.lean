module

public import P.M59023

@[expose] public section

namespace w387988

open NumberField Height Real w054764

private theorem w683401 {L : Type} [Field L] {r : ℕ} (β : Fin (r + 1) → L)
    (w : AbsoluteValue L ℝ) : ∃ i, w (β i) = ⨆ j, w (β j) :=
  exists_eq_ciSup_of_finite

theorem w568001 : w268108 := by
  intro L _ _ r β hβ
  choose c hc using fun w : AbsoluteValue L ℝ => w683401 β w
  refine ⟨fun w => c w.1, fun w => c w.1, ?_⟩
  have w713276 : β ≠ 0 := fun h => hβ 0 (congrFun h 0)
  have hpos : ∀ w : AbsoluteValue L ℝ, 0 < w (β (c w)) := fun w => w.pos (hβ _)
  have e₁ : ∀ v : InfinitePlace L, (⨆ i, v (β i)) = v (β (c v.1)) := fun v => (hc v.1).symm
  have e₂ : ∀ v : FinitePlace L, (⨆ i, v (β i)) = v (β (c v.1)) := fun v => (hc v.1).symm
  have p₁ : ∀ v : InfinitePlace L, 0 < v (β (c v.1)) := fun v => hpos v.1
  have p₂ : ∀ v : FinitePlace L, 0 < v (β (c v.1)) := fun v => hpos v.1
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq w713276]
  simp only [e₁, e₂]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (p₁ v) _).ne'
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) p₂).ne',
    Real.log_prod fun v _ => (pow_pos (p₁ v) _).ne', Real.log_finprod p₂]
  simp only [Real.log_pow]

end w387988
