module
public import P.M46888

@[expose] public section

namespace w439130.w000119.v692232

namespace w913134

theorem w395512 (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

theorem w204359 (q : ℕ) : Primrec (w671148 q) := by
  have w354342 : Primrec fun l : ℕ => (l + w030278 q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate w354342 (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [w671148, w395512]

theorem w766320 (q : ℕ) :
    Primrec fun l => 2 * (8 * (w671148 q l + 1) ^ 2 * (l + (w606390 q + 2))) := by
  have hsucc : Primrec fun l => w671148 q l + 1 :=
    Primrec.nat_add.comp (w204359 q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (w606390 q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

theorem w490717 (q : ℕ) : Primrec (w634447 q) := by
  have w015207 : Primrec fun l => 2 * w671148 q l :=
    Primrec.nat_mul.comp (.const 2) (w204359 q)
  have w424931 : Primrec₂ fun (_ : ℕ) (N : ℕ) => (N + 1) * N :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.right (Primrec₂.const 1)) Primrec₂.right
  exact (Primrec.nat_iterate w015207 (w766320 q) w424931).of_eq fun l => rfl

end w913134

open w913134 in
theorem w265874 : w913134 :=
  fun q => ⟨(w204359 q).to_comp, (w490717 q).to_comp⟩

end w439130.w000119.v692232
