module

public import P.M24752
public import P.M81766
public import P.M48652

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w281391

open w883580 w357961 w357961.w080701 w903466

theorem w845277 {Q Q₂ : ℕ} [NeZero Q₂] {B₂ : w131897 → ZMod Q₂} (hB : w369767 B₂) {V : w131897 → ℕ}
    (hV : ∀ o, V o < Q) :
    v780494 (fun o => (((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) ≤ (Q : ℝ) / Q₂ := by
  classical
  have himp : ∀ o, ((((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) →
      Q₂ ≤ (B₂ o).val + Q := by
    intro o h
    by_contra hlt
    push_neg at hlt
    have w861506 : V o < Q₂ := by have := hV o; omega
    have w573381 : ((V o : ℕ) : ZMod Q₂).val = V o := ZMod.val_natCast_of_lt w861506
    have hsum : (B₂ o).val + ((V o : ℕ) : ZMod Q₂).val < Q₂ := by rw [w573381]; have := hV o; omega
    apply h
    rw [ZMod.val_add_of_lt hsum, w573381]
    push_cast
    ring
  refine le_trans (w883580.w612694 himp) ?_
  have hc := w883580.w196986.w645179 hB (fun b : ZMod Q₂ => Q₂ ≤ b.val + Q) Q (by
    intro _
    calc (Finset.univ.filter fun b : ZMod Q₂ => Q₂ ≤ b.val + Q).card
        ≤ (Finset.Ico (Q₂ - Q) Q₂).card := by
          refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_) (fun b _ b' _ h => ZMod.val_injective Q₂ h)
          have hb' := (Finset.mem_filter.1 hb).2
          have hlt := ZMod.val_lt b
          simp only [Finset.coe_Ico, Set.mem_Ico]
          omega
      _ = Q₂ - (Q₂ - Q) := Nat.card_Ico _ _
      _ ≤ Q := by omega)
  rwa [ZMod.card] at hc

end w920300.v476208.w281391
