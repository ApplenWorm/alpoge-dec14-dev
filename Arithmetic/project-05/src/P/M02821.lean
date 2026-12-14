module
public import P.M36100

@[expose] public section

namespace w439130.w409989.w451509

private theorem w783949 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w921921 (m n : ℕ) : w351061.w719260 m n = (fun y : ℕ => 2 ^ y)^[m] n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem w240401 : w382169 := by
  have h : Primrec fun p : ℕ × ℕ => (fun y : ℕ => 2 ^ y)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (w783949.comp (Primrec.const 2) Primrec.snd).to₂
  have h₂ : Primrec₂ w351061.w719260 := h.of_eq fun p => (w921921 p.1 p.2).symm
  exact h₂.to_comp

end w439130.w409989.w451509
