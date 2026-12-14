module

public import P.M08298
public import P.M23456
public import P.M26091
public import P.M88747
public import P.M09226

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w972524

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w626818 {Γ : Type} [Fintype Γ] (X : w131897 → Γ) (hX : w369767 X) {t : ℝ≥0} (ht : 0 < t)
    (R₀ : ℕ) :
    ∃ c : w904492.v174840 w.A.M, c.z = w904492.w381057 R₀ (t • w851296 w.A.tow058570 X) ∧
      ∀ y : w.A.M.F, v050344 X y → ∀ R : ℕ, w560912.w746031 c.z c.z' (w904492.w381057 R (t • y)) := by
  obtain ⟨B, hB⟩ := w369767.w763413 hX
  have w339905 : w560912.w880964 (w851296 w.A.tow058570 X) (B.v480196 w.A.tow058570) := by
    have := w036615.w224517 (W := w.A.tow058570) B
    rwa [hB.top] at this
  have w132991 : (t⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero ht.ne'
  obtain ⟨c, -, hcz, w028350⟩ := w904492.w957648 w339905 w132991 0 R₀
  refine ⟨c, ?_, ?_⟩
  · rw [hcz, inv_inv, w560912.w352774]
  · intro y hy R
    have w275887 : w560912.w746031 (w851296 w.A.tow058570 X) (B.v480196 w.A.tow058570) y := by
      have := w036615.w626181 (W := w.A.tow058570) (v050344.on hy (B := B) hB.ge)
      rwa [hB.top] at this
    have hyc : w560912.w746031 c.z c.z' y := fun a => w028350 _ (w275887 a)
    have w722735 : w560912.w746031 c.z c.z' (t • y) := c.w224517.w426290 hyc t
    have hst : w000164.w534107 (w904492.w381057 R (t • y)) (t • y) := by
      intro a
      simp only [w904492.w381057, w560912.w722726, w560912.w664324]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    exact hst.w990904 c.w224517 w722735

end w920300.w972524
