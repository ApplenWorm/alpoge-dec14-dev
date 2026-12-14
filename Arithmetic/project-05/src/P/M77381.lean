module
public import P.M01553

@[expose] public section

namespace w439130.w859866.w451509

namespace w092470

variable {α : Type*} [Primcodable α] {f g h : α → ℕ}

theorem w043436 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem w202011 (n : ℕ) :
    (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem w801120 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq w202011

theorem w145504 (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => w786390 (f a) (g a) :=
  Primrec.nat_mul.comp (w801120.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
    (w043436.comp (Primrec.succ.comp (Primrec.nat_mul.comp hf hg)) (Primrec.nat_mul.comp (Primrec.const 2) hf))

theorem w881910 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => w405118 (f a) (g a) (h a) :=
  w043436.comp (Primrec.nat_mul.comp (w145504 hf hg) hg) hh

theorem w763395 (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => w843416 (f a) (g a) :=
  w043436.comp (Primrec.succ.comp hf) (w043436.comp (Primrec.succ.comp hf) hg)

theorem w996272 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => w008147 (f a) (g a) (h a) :=
  Primrec.nat_mul.comp
    (w763395 (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hf) hh))
    (Primrec.nat_mul.comp (Primrec.succ.comp hf) (Primrec.succ.comp hg))

end w092470

open w092470 in
theorem w792001 : w092470 := by
  have hr : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hH : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hK₂ := Primrec.nat_mul.comp (w881910 hr hH (Primrec.const 2)) (w763395 hr (Primrec.const 100))
  have hK := Primrec.nat_mul.comp (w881910 hr hH hk) (w763395 hr (Primrec.const 100))
  have h := Primrec.nat_add.comp
    (Primrec.nat_add.comp hr (Primrec.nat_mul.comp (w996272 hr hH hN)
      (Primrec.nat_add.comp hC (Primrec.nat_mul.comp (Primrec.const 5) hK₂))))
    (Primrec.nat_mul.comp (Primrec.const 5) hK)
  exact (h.of_eq fun _ => rfl).to_comp

end w439130.w859866.w451509
