module
public import P.M18976
public import P.M37319

@[expose] public section

namespace w439130.w409989.w451509

namespace w478673

variable {α : Type*} [Primcodable α]

theorem w914910 : Computable₂ fun a b : ℕ => a * b := Primrec.nat_mul.to_comp

theorem w598181 : Computable₂ fun a b : ℕ => a + b := Primrec.nat_add.to_comp

theorem w889276 : Computable₂ fun a n : ℕ => a ^ n := w439130.w966260.w451509.w043436.to_comp

theorem w661826 : Computable Nat.factorial := w439130.w966260.w451509.w801120.to_comp

theorem w213910 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) {d H j : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hj : Computable j) :
    Computable fun a => w218176 T (d a) (H a) (j a) := by
  have hT' : Computable fun a => T (d a + 1) (j a) :=
    hT.comp (w598181.comp hd (Computable.const 1)) hj
  have h : Computable fun a => 3 ^ (d a * T (d a + 1) (j a) * (1 + H a)) :=
    w889276.comp (Computable.const 3)
      (w914910.comp (w914910.comp hd hT') (w598181.comp (Computable.const 1) hH))
  exact h.of_eq fun _ => rfl

theorem w413626 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (w898079 T) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have h : Computable fun p : ℕ × ℕ =>
      w218176 T p.1 (Nat.factorial (p.1 + 1)) p.2 + 1 :=
    w598181.comp
      (w213910 hT hk
        (w661826.comp (w598181.comp hk (Computable.const 1))) Computable.snd)
      (Computable.const 1)
  exact h.of_eq fun _ => rfl

end w478673

open w478673 in
theorem w542630 : w478673 := by
  intro T hT
  have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hj : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
  have w724196 := w213910 hT hd hH hj
  have hshift := w413626 hT
  refine ⟨w724196, hshift, ?_, ?_⟩
  · have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have h : Computable fun p : ℕ × ℕ =>
        w898079 T p.1 (2 * p.2 + 1) ^ 2 * (p.1 + 1) ^ (2 * p.1) :=
      w914910.comp
        (w889276.comp
          (hshift.comp hk
            (w598181.comp (w914910.comp (Computable.const 2) Computable.snd)
              (Computable.const 1)))
          (Computable.const 2))
        (w889276.comp (w598181.comp hk (Computable.const 1))
          (w914910.comp (Computable.const 2) hk))
    exact h.of_eq fun _ => rfl
  · have h : Computable fun x : ℕ × ℕ × ℕ =>
        (x.1 + 1) * x.2.1 * w218176 T x.1 x.2.1 x.2.2 :=
      w914910.comp
        (w914910.comp (w598181.comp hd (Computable.const 1)) hH) w724196
    exact h.of_eq fun _ => rfl

end w439130.w409989.w451509
