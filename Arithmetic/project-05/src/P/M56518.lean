module
public import P.M46566

@[expose] public section

namespace w439130.w409989.w451509

private theorem w099171 :
    Primrec fun p : ℕ × ℕ × ℕ => w236745 p.1 p.2.1 p.2.2 := by
  unfold w236745
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hκ : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hC : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have h4 : Primrec fun p : ℕ × ℕ × ℕ => 4 * p.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) hκ
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hk h4) hC) (Primrec.const 8)

theorem w997757 : w701483 :=
  w099171.to_comp

end w439130.w409989.w451509
