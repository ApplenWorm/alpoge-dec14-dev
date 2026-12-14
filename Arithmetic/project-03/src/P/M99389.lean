module

public import P.M75280

@[expose] public section

namespace w439130.v447140.v804606

variable {α : Type*} [Primcodable α]

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem w801120 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w043436.to_comp.comp hf hg

private theorem w661826 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  w801120.to_comp.comp hf

private theorem w540486 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => ∑ i ∈ Finset.range (N a), F a i := by
  refine (Computable.nat_rec (h := fun a p => F a p.1 + p.2) hN (.const 0)
    (Primrec.nat_add.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; exact Nat.add_comm _ _

private theorem w980719 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => w026530 (d a) := by
  unfold w026530
  exact w889276 (w914910 (.const 2) hd) (w598181 hd (.const 1))

private theorem w038771 {N : α → ℕ} (hN : Computable N) :
    Computable fun a => w558593 (N a) := by
  unfold w558593
  exact w661826 (w980719 (w661826 hN))

private theorem w333493 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => w620534 (N a) (M a) := by
  unfold w620534
  exact w914910 (w661826 hN) (w889276 (w914910
    (w889276 hN hN) (w889276 (w598181 hM (.const 1)) hN)) hN)

private theorem w899324 {N M L R : α → ℕ} (hN : Computable N)
    (hM : Computable M) (hL : Computable L) (hR : Computable R) :
    Computable fun a => w103718 (N a) (M a) (L a) (R a) := by
  unfold w103718
  exact w914910 (w914910 (w914910 (w889276 hN (.const 2))
    (w889276 (w598181 hM (.const 1)) hL))
    (w889276 (w914910 (.const 2) hL) hN)) hR

private theorem w352400 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => w014511 (N a) (M a) := by
  unfold w014511
  exact w899324 hN hM (w038771 hN)
    (w333493 hN hM)

private theorem w316424 {A : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => w650601 A (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), A p.2 (N p.1) d :=
    w540486 (w598181 (w661826 hN') (.const 1))
      (hA.comp (Computable.pair (Computable.snd.comp .fst)
        (Computable.pair (hN'.comp .fst) .snd)))
  unfold w650601
  exact w540486 (w598181 hN (.const 1)) inner

private theorem w111084 {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => w939136 C (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), C p.2 d :=
    w540486 (w598181 (w661826 hN') (.const 1))
      (hC.comp (Computable.pair (Computable.snd.comp .fst) .snd))
  unfold w939136
  exact w540486 (w598181 hN (.const 1)) inner

private theorem w479594 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => w822122 A C (N a) (M a) := by
  have hR := w352400 hN hM
  unfold w822122
  exact w598181 (w598181 (w914910 (w316424 hA hN)
    (w598181 (w598181 (w598181 (.const 1)
      (w914910 (w038771 hN) (w598181 hM (.const 1))))
      (w914910 hN hR))
      (w914910 (w111084 hC hN) (w598181 hM (.const 2))))) hR)
    (.const 1)

private theorem w982845 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => w315025 A C (N a) (M a) := by
  have term : Computable fun p : α × ℕ =>
      w558593 p.2 * (w822122 A C p.2 (M p.1) + 1) :=
    w914910 (w038771 .snd)
      (w598181 (w479594 hA hC .snd (hM.comp .fst)) (.const 1))
  unfold w315025
  exact w598181 (w540486 (w598181 hN (.const 1)) term) hN

private theorem w297355 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => w692589 A C (N a) (M a) := by
  unfold w692589
  exact w598181 (w982845 hA hC hN hM) (w038771 hN)

theorem w969478 : w644945 := by
  intro A C hA hC
  exact ⟨w038771 Computable.id,
    w982845 hA hC .fst .snd,
    w297355 hA hC .fst .snd⟩

end w439130.v447140.v804606
