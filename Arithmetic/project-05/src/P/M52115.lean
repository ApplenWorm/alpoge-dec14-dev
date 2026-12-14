module
public import P.M24121
public import P.M72202

@[expose] public section

namespace w387988

variable {α : Type} [Primcodable α]

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w470959 : Computable fun p : ℕ × ℕ => w531394 p.1 :=
  w566726.1.comp Computable.fst

private theorem w323944 : Computable₂ w912556 :=
  show Computable fun p : ℕ × ℕ => (p.2 + w004530) * w531394 p.1 from
    w914910 (w598181 Computable.snd (Computable.const _)) w470959

private theorem w985008 : Computable₂ w572541 :=
  show Computable fun p : ℕ × ℕ => (7 * p.2 + w004530) * w531394 p.1 from
    w914910
      (w598181 (w914910 (Computable.const 7) Computable.snd) (Computable.const _))
      w470959

private theorem w121309 : Computable₂ w716031 :=
  show Computable fun p : ℕ × ℕ => 2 * (8 * w531394 p.1 * (2 * p.2 + 20) + 1) + 1 from
    w598181 (w914910 (Computable.const 2)
      (w598181 (w914910 (w914910 (Computable.const 8)
        w470959)
        (w598181 (w914910 (Computable.const 2) Computable.snd)
          (Computable.const 20))) (Computable.const 1))) (Computable.const 1)

theorem w946674 : w273175 :=
  ⟨w323944, w985008,
    w121309⟩

end w387988
