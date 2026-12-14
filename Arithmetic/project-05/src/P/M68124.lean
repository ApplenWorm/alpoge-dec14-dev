module
public import P.M01028

@[expose] public section

namespace w439130.w409989.w451509

private theorem w043436 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  show (fun x => a * x)^[n] 1 = a ^ n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private theorem w801120 : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) 1 fun k acc => (k + 1) * acc) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem w950470 {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun x n => ∑ i ∈ Finset.range n, f x i := by
  have h := Primrec.nat_rec (f := fun _ : α => 0) (g := fun x p => p.2 + f x p.1) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine h.of_eq fun x n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem w140207 : Primrec w159980 := by
  have w907166 : Primrec w938845 :=
    Primrec.nat_add.comp (w043436.comp (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id)
      (Primrec.const 2)) (Primrec.const 100)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (w043436.comp w907166 Primrec.id))
    (Primrec.nat_mul.comp (Primrec.const 5)
      (w043436.comp (Primrec.nat_mul.comp (Primrec.const 1200) Primrec.id) Primrec.id))

private theorem w420457 : Primrec₂ w482472 := by
  have w158765 : Primrec fun p : ℕ × ℕ => p.1 + 2 := Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 8)
          (w043436.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))))
        (Primrec.nat_mul.comp (Primrec.const 2) (w140207.comp w158765)))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    (Primrec.const 1)

private theorem w768335 : Primrec₂ w480848 := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hj : Primrec fun p : ℕ × ℕ => p.2 + 1 := Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => f p ^ 2 :=
    fun hf => w043436.comp hf (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 128) (hsq hg)) (hsq hj))
        (Primrec.const 1))
      Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hj)
      (hsq (w801120.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hg) hj) (Primrec.const 1)))))

private theorem w504283 : Primrec₂ fun a j : ℕ =>
    ∑ g ∈ Finset.range (w482472 a j + 1),
      w480848 g (2 * (j + 1) * w482472 a j ^ (a + 1)) := by
  have w469651 : Primrec fun q : (ℕ × ℕ) × ℕ => w482472 q.1.1 q.1.2 :=
    w420457.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hf : Primrec₂ fun (p : ℕ × ℕ) (g : ℕ) =>
      w480848 g (2 * (p.2 + 1) * w482472 p.1 p.2 ^ (p.1 + 1)) :=
    w768335.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
        (w043436.comp w469651 (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))))
  exact (w950470 hf).comp Primrec.id
    (Primrec.nat_add.comp (w420457.comp Primrec.fst Primrec.snd) (Primrec.const 1))

private theorem w316097 {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable (w439628 c) := by
  have hk : Computable fun k : ℕ => 60 * k := (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id).to_comp
  exact Primrec.nat_add.to_comp.comp
    (w043436.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (w043436.to_comp.comp (Computable.const 4) hk)
        (hc.comp hk (Computable.const 1)))
      (Computable.const 2))
    (Computable.const 1)

theorem w374909 : w030449 := by
  intro c hc
  have w623877 : Computable fun p : ℕ × ℕ => 8 * (p.2 + 1) * w439628 c (p.1 + 2) ^ (p.1 + 1) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))).to_comp
      (w043436.to_comp.comp
        ((w316097 hc).comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).to_comp)
  exact (Primrec.nat_add.to_comp.comp w623877 w504283.to_comp).to₂

end w439130.w409989.w451509
