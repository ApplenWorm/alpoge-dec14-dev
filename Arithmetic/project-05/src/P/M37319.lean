module
public import P.M88777

@[expose] public section

namespace w439130.w966260.w451509

def w154304 (N : ℕ) : ℕ := (N + 1) * N

theorem w651661 (N : ℕ) : N ≤ w154304 N := by
  unfold w154304
  nlinarith

theorem w310013 (S N : ℕ) : N ≤ w154304^[S] N := by
  induction S generalizing N with
  | zero => simp
  | succ S ih =>
    rw [Function.iterate_succ_apply]
    exact (w651661 N).trans (ih _)

theorem w742401 (S N : ℕ) : w016447 S N = w154304^[S] N := by
  induction S generalizing N with
  | zero => rfl
  | succ S ih =>
    rw [w016447, ih, Function.iterate_succ_apply]
    exact max_eq_right ((w651661 N).trans (w310013 S _))

theorem w644364 (a n : ℕ) : (fun x => a * x)^[n] 1 = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem w043436 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun p => w644364 p.1 p.2

def w959616 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, (p.1 + 1) * p.2)

theorem w540941 (n : ℕ) : w959616^[n] (0, 1) = (n, n.factorial) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, w959616, Nat.factorial_succ]

theorem w801120 : Primrec Nat.factorial := by
  have w424931 : Primrec w959616 :=
    Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  have h : Primrec fun n : ℕ => (w959616^[n] (0, 1)).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.const (0, 1)) (w424931.comp Primrec.snd).to₂)
  exact h.of_eq fun n => by rw [w540941]

theorem w265874 : w913134 := by
  refine ⟨?_, ?_, ?_⟩
  · have w424931 : Primrec w154304 := Primrec.nat_mul.comp Primrec.succ Primrec.id
    have h : Primrec fun p : ℕ × ℕ => w154304^[p.1] p.2 :=
      Primrec.nat_iterate Primrec.fst Primrec.snd (w424931.comp Primrec.snd).to₂
    exact (h.of_eq fun p => (w742401 p.1 p.2).symm).to₂.to_comp
  · have h : Primrec fun p : ℕ × ℕ => w332908 p.1 p.2 :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (w043436.comp (Primrec.const 2) Primrec.fst) (Primrec.succ.comp Primrec.fst))
        Primrec.snd
    exact h.to₂.to_comp
  · have hsum : Primrec fun a : ℕ × ℕ × ℕ => a.1 + a.2.1 :=
      Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have h : Primrec fun a : ℕ × ℕ × ℕ => w037786 a.1 a.2.1 a.2.2 :=
      Primrec.nat_mul.comp (w801120.comp hsum) (w043436.comp (Primrec.snd.comp Primrec.snd) hsum)
    exact h.to_comp

end w439130.w966260.w451509
