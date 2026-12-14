import P.M49271

namespace w439130.w906888.w487073.w451509
open w439130.V.w618655 (w126701)

namespace w484088

private theorem w696124 (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem w988441 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [w696124]
  exact Computable.nat_rec Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.snd))).to₂

private theorem w297295 {B : ℕ → ℕ} (hB : Computable B) : Computable (w347205 B) := by
  have w081924 : ∀ m, Computable fun k : ℕ => k + m := fun m =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)
  have w462571 : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (w081924 2) (w081924 2)
  exact Primrec.nat_add.to_comp.comp w462571 ((w988441 hB).comp (w081924 1))

private theorem w550411 (w513829 : w439130.V.w618655.w011933) {G : ℕ → ℕ} (hG : Computable G)
    (n : ℕ) : Computable (w126701^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact w513829 _ ih

end w484088

open w484088 in
theorem w942999 : w484088 := fun w513829 _ hB =>
  w550411 w513829 (w297295 hB) 7

end w439130.w906888.w487073.w451509
