module
public import P.M49231

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem w016051 : Primrec fun n : ℕ => 3 * n + 2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 2)

private theorem w763395 : Primrec w843416 :=
  w043436.comp (Primrec.const 2) (w043436.comp (Primrec.const 2) Primrec.succ)

private theorem w122472 : Primrec w096023 :=
  Primrec.nat_mul.comp (Primrec.const 104)
    (w043436.comp (w763395.comp w016051) (Primrec.const 3))

private theorem w228129 {C₁ C₂ : ℕ → ℕ} (h₁ : Computable C₁)
    (h₂ : Computable C₂) : Computable (w260675 C₁ C₂) := by
  have hs := w016051.to_comp
  have hω : Computable fun n => w843416 (3 * n + 2) ^ 2 :=
    (w043436.comp (w763395.comp w016051)
      (Primrec.const 2)).to_comp
  have ht : Computable fun n => w511098 C₁ C₂ (3 * n + 2) :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const 2)
        (w122472.comp w016051)).to_comp)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8)
        (Primrec.nat_add.to_comp.comp (h₁.comp hs) (h₂.comp hs)))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const (48 + 2 * w104785))
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 9) hω) ht))
    w122472.to_comp) h₁

theorem w975725 : w508268 := by
  intro hc K C hK hC
  obtain ⟨hS, hN, -⟩ := hc K C hK hC
  exact w228129 hS hN

end w387988.w007212
