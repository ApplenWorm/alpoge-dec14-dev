import P.M74068

namespace w439130.v447140.v804606

namespace w141059

variable {α : Type} [Primcodable α]

theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem w801120 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

theorem mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

theorem pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  w043436.comp hf hg

theorem v576702 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a).factorial :=
  w801120.comp hf

theorem w719260 (h : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => w351061.w719260 h (f a) := by
  induction h with
  | zero => exact hf.of_eq fun a => by rw [w351061.w719260]
  | succ h ih => exact (pow (Primrec.const 2) ih).of_eq fun a => by rw [w351061.w719260]

end w141059

open w141059 in
theorem w826278 : Primrec₂ w490258 := by
  have c : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have N : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have M : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have w966260 := add N (c 1)
  have w064955 := add M (c 1)
  have F := v576702 N
  have w459039 := add F (c 1)
  have P := v576702 (pow (mul (c 2) F) w459039)
  have R := mul (mul (mul (pow N (c 2)) (pow w064955 P)) (pow (mul (c 2) P) N))
    (mul F (pow (mul (pow N N) (pow w064955 N)) N))
  have W := pow (c 2) (pow (c 2) (w719260 4 (add (add (add N N) F) (c 440))))
  have S := add (add (add (c 1) (mul P w064955)) (mul N R))
    (mul (mul w966260 (mul w459039 (mul (c 2) (pow F (c 3))))) (add M (c 2)))
  have T := add (add (mul (mul w966260 (mul w459039 W)) S) R) (c 1)
  have B := add (add (mul w966260 (mul P (add T (c 1)))) N) P
  exact Primrec₂.mk (B.of_eq fun p => by simp only [w490258])

theorem w215774 : Computable₂ w490258 :=
  w826278.to_comp

end w439130.v447140.v804606
