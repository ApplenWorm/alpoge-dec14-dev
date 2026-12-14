module
public import P.M20550

@[expose] public section

namespace w439130.w165611.w451509

namespace w270430

theorem w688151 {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) :
    Primrec₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have w424931 : Primrec₂ fun (δ : ℕ) (p : ℕ × ℕ) => p.2 + B δ p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (hB.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec (Primrec.const 0) w424931
  refine hrec.of_eq fun δ n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end w270430

open w270430 in
theorem w431214 : w270430 := by
  intro B hB
  have hS := w688151 hB
  have h : Primrec₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3))
      (hS.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
  exact h.of_eq fun δ d => rfl

end w439130.w165611.w451509
