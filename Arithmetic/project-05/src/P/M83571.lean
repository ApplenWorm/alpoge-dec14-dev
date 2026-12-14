module
public import P.M65462

@[expose] public section

namespace w439130.w409989.w451509

namespace w091231

variable {α : Type*} [Primcodable α]

theorem w858444 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun a n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih]

theorem w043436 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a :=
  w858444.comp hf hg

theorem w058035 {m k : α → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec fun a => w634564 (m a) (k a) :=
  w043436 (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hk hm)) hk

theorem w474473 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => w255457 (m a) (k a) (c a) := by
  have hS := w058035 hm hk
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.const 1) hS)
    (w043436
      (Primrec.nat_mul.comp (w043436 (Primrec.nat_add.comp hc (Primrec.const 1)) hk)
        (w043436 (Primrec.nat_mul.comp hS (w043436 hk hk))
          (Primrec.nat_add.comp hk (Primrec.const 1))))
      hk)

theorem w103591 {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a => w112405 (k a) :=
  w043436 (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hk)

theorem w982123 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => w559856 (m a) (k a) (c a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (w474473 hm hk hc))
      (w043436 (w103591 hk) (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 2) (w043436 hk hk))

theorem w899922 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, w559856 p.1 k (K (k - 1)) := by
  have hbound : Computable fun r : ℕ × ℕ × ℕ => w559856 r.1 r.2.1 r.2.2 :=
    (w982123 Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have w379370 : Computable fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1)) :=
    Computable.pair Computable.fst (Computable.pair Computable.snd
      (hK.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp))
  have w220495 : Computable fun q : ℕ × ℕ => w559856 q.1 q.2 (K (q.2 - 1)) :=
    Computable.comp (f := fun r : ℕ × ℕ × ℕ => w559856 r.1 r.2.1 r.2.2)
      (g := fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1))) hbound w379370
  have w286148 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1) :=
    Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have w424931 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ =>
      x.2.2 + w559856 x.1.1 x.2.1 (K (x.2.1 - 1)) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.comp (f := fun q : ℕ × ℕ => w559856 q.1 q.2 (K (q.2 - 1)))
        (g := fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1)) w220495 w286148)
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun p q => q.2 + w559856 p.1 q.1 (K (q.1 - 1)))
    Computable.snd (Computable.const 0) w424931.to₂).of_eq ?_
  rintro ⟨m, n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, ← ih]

end w091231

open w091231 in
theorem w973197 : w091231 := by
  refine ⟨w982123 Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd), fun K hK => ?_⟩
  have hsum := w899922 hK
  have w379370 : Computable fun m : ℕ => (m, m + 2) :=
    Computable.pair Computable.id (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  have w998640 : Computable fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 2), w559856 m k (K (k - 1)) :=
    Computable.comp (f := fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, w559856 p.1 k (K (k - 1)))
      (g := fun m : ℕ => (m, m + 2)) hsum w379370
  exact Primrec.nat_add.to_comp.comp (Computable.const 1) w998640

end w439130.w409989.w451509
