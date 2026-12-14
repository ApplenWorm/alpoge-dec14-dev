module
public import P.M04249

@[expose] public section

namespace w387988

private theorem w713737 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w450602 : Primrec₂ w491117 := by
  have hd : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have w513829 : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hc : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have w110546 : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hd (hc 1)
  have h3 : Primrec fun p : ℕ × ℕ => 3 ^ p.2 := w713737.comp (hc 3) w513829
  have h2 : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) := w713737.comp (hc 2) w110546
  have w004267 : Primrec fun p : ℕ × ℕ => 9 ^ (p.1 * p.2) :=
    w713737.comp (hc 9) (Primrec.nat_mul.comp hd w513829)
  have hbase : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h2 w004267) (hc 1)
  have w462571 : Primrec fun p : ℕ × ℕ => (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1) :=
    w713737.comp hbase w110546
  have w264725 : Primrec fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) :=
    Primrec.nat_mul.comp h3 (Primrec.nat_mul.comp hd w462571)
  exact w264725

theorem w355039 : w750875 :=
  w450602.to_comp

end w387988
