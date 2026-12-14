import P.M35996

namespace w439130.w276051.w991617

open w439130.V.w618655

abbrev w584747 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ) : Prop := ∀ ⦃n x⦄, x ≤ H^[n] b → F x ≤ H^[n + c] b

abbrev w532188 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y⦄, x ≤ H^[n] b → y ≤ H^[n] b → F x y ≤ H^[n + c] b

abbrev w434594 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → F x y z ≤ H^[n + c] b

abbrev w645740 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z u⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → u ≤ H^[n] b → F x y z u ≤ H^[n + c] b

variable {H F : ℕ → ℕ} {b n x y m : ℕ}

theorem v796781 (hx : x ≤ m) : x - y ≤ m := (Nat.sub_le _ _).trans hx

theorem v463046 (hx : x ≤ m) : x / y ≤ m := (Nat.div_le_self _ _).trans hx

variable (h : w767388 H)
include h

theorem w574652 (hx : x ≤ 1000) (hn : 2 ≤ n) : x ≤ H^[n] b := h.up (hx.trans (h.w397981 b)) hn

theorem v812981 (c : ℕ) (hm : m ≤ H^[n] b) (hF : ∀ i, i ≤ H^[n] b → F i ≤ H^[n + c] b) :
    ∑ i ∈ Finset.range m, F i ≤ H^[n + c + 1] b := by
  have := Finset.sum_le_card_nsmul _ F _ fun i hi => hF i ((Finset.mem_range.1 hi).le.trans hm)
  rw [Finset.card_range, smul_eq_mul] at this
  exact this.trans (h.v904578 (h.up hm (Nat.le_add_right _ _)) le_rfl)

theorem w061715 (hF : ∀ t, F t ≤ H t) : w584747 H b 1 F := fun _ _ hx => (hF _).trans (h.v073861 hx)

end w439130.w276051.w991617
