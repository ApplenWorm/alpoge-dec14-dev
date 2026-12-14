module

public import P.M56327

@[expose] public section

namespace w387988

variable {α : Type} [Primcodable α]

private theorem w252459 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem w576139 (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y s => (y + 1) * s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem w801120 : Primrec fun n : ℕ => n.factorial := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  exact (w576139 n).symm

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w252459.to_comp.comp hf hg

private theorem w101003 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem w661826 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  w801120.to_comp.comp hf

private theorem w739805 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => f a + 1 :=
  w598181 hf (Computable.const 1)

private theorem w202821 : Computable w124985 :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    w889276 (w914910 (Computable.const 2) (w739805 Computable.id))
      (w889276 (Computable.const 2) (w739805 Computable.id))

private theorem w401497 : Computable₂ w040656 := by
  have hA : Computable fun p : ℕ × ℕ => p.1 + 1 := w739805 Computable.fst
  have hn : Computable fun p : ℕ × ℕ => p.2 + 1 := w739805 Computable.snd
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Computable f → Computable fun p => f p ^ 2 :=
    fun hf => w889276 hf (Computable.const 2)
  have hQ : Computable fun p : ℕ × ℕ => 192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 :=
    w914910 (w914910 (Computable.const _) (hsq hA)) (hsq hn)
  have hE : Computable fun p : ℕ × ℕ => 24 * (p.1 + 1) * (p.2 + 1) :=
    w914910 (w914910 (Computable.const 24) hA) hn
  have hB : Computable fun p : ℕ × ℕ =>
      3 * ((p.1 + 1) + 1 + (p.1 + 1) ^ 2) + 6 +
        3 ^ 25 * (192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2) ^ (24 * (p.1 + 1) * (p.2 + 1)) :=
    w598181
      (w598181
        (w914910 (Computable.const 3)
          (w598181 (w739805 hA) (hsq hA)))
        (Computable.const 6))
      (w914910 (Computable.const _) (w889276 hQ hE))
  exact w889276 (Computable.const 3) hB

private theorem w480994 : Computable₂ w890315 := by
  have hL : Computable fun p : ℕ × ℕ => w040656 w118682 p.2 :=
    w401497.comp (Computable.const w118682) Computable.snd
  have hV : Computable fun p : ℕ × ℕ => w001400 w124985 p.2 :=
    show Computable fun p : ℕ × ℕ => 320 * 3 ^ 44 * w124985 p.2 from
      w914910 (Computable.const _) (w202821.comp Computable.snd)
  have h : Computable fun p : ℕ × ℕ => p.1.factorial *
      max (w040656 w118682 p.2 * (6 * (w118682 + 1) * (p.2 + 1)) ^ p.1)
        (w001400 w124985 p.2 * (p.2 + 4) ^ p.1) :=
    w914910 (w661826 Computable.fst)
      (w101003
        (w914910 hL
          (w889276
            (w914910 (Computable.const _) (w739805 Computable.snd))
            Computable.fst))
        (w914910 hV
          (w889276 (w598181 Computable.snd (Computable.const 4))
            Computable.fst)))
  exact h

private theorem w297819 : Computable₂ w834170 :=
  show Computable fun p : ℕ × ℕ => 3 * w890315 p.1 p.2 from
    w914910 (Computable.const 3) w480994

theorem w679277 : w380284 :=
  ⟨w401497, w480994, w297819⟩

end w387988
