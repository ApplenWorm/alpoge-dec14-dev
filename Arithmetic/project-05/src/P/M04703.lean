module
public import P.M53100

@[expose] public section

namespace w387988

variable {α : Type} [Primcodable α]

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem w696124 (f : ℕ → ℕ) (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), f e =
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun k s => f (k + 1) + s) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, add_comm]

private theorem w988441 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun d => ∑ e ∈ Finset.range (d + 1), f e := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) => f (q.1 + 1) + q.2 :=
    w598181 (hf.comp (w598181 (Computable.fst.comp Computable.snd)
      (Computable.const 1))) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const (f 0)) step).of_eq fun d =>
    (w696124 f d).symm

private theorem w706789 : Computable₂ w491117 :=
  show Computable fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) from
    w914910 (w889276 (Computable.const 3) Computable.snd)
      (w914910 Computable.fst
        (w889276
          (w598181
            (w914910
              (w889276 (Computable.const 2)
                (w598181 Computable.fst (Computable.const 1)))
              (w889276 (Computable.const 9)
                (w914910 Computable.fst Computable.snd)))
            (Computable.const 1))
          (w598181 Computable.fst (Computable.const 1))))

private theorem w073505 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable (w033135 B) :=
  show Computable fun d => (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1) from
    w914910 (w598181 Computable.id (Computable.const 1))
      (w598181 (w988441 (hB.comp Computable.id (Computable.const 1)))
        (Computable.const 1))

private theorem w119139 {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (w085275 A C) :=
  w988441 (w598181 (hA.comp Computable.id (Computable.const 0)) hC)

private theorem w627869 {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (w671666 A C) :=
  have hM := w119139 hA hC
  show Computable fun d =>
      2 * (5 + w085275 A C d + w085275 A C d * w085275 A C d * d) from
    w914910 (Computable.const 2)
      (w598181 (w598181 (Computable.const 5) hM)
        (w914910 (w914910 hM hM) Computable.id))

private theorem w275451 {A : ℕ → ℕ → ℕ} {C g : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) (hg : Computable g) : Computable (w883260 A C g) :=
  have hK := w627869 hA hC
  show Computable fun d => w671666 A C d * g d + w671666 A C d + 1 from
    w598181 (w598181 (w914910 hK hg) hK) (Computable.const 1)

theorem w780535 : w381327 :=
  ⟨w073505 w706789, fun _ _ hA hC =>
    w275451 hA hC (w073505 w706789)⟩

end w387988
