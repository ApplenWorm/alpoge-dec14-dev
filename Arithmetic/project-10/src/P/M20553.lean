module
public import P.M40494

@[expose] public section

namespace w387988.w304991

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem w598181 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w101003 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => max (f n) (g n) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem w889276 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  w043436.to_comp.comp hf hg

private theorem w554224 : Computable w843416 :=
  w889276 (Computable.const 2)
    (w889276 (Computable.const 2) (w598181 Computable.id (Computable.const 1)))

private theorem w264208 {K C : ℕ → ℕ} (hK : Computable K)
    (hC : Computable C) : Computable (w549015 K C) := by
  have hs : Computable fun n : ℕ => 80 * n + 79 :=
    w598181 (w914910 (Computable.const 80) Computable.id) (Computable.const 79)
  exact w914910 (w914910 (w914910 (w914910
    (Computable.const (36 * w452801)) (w554224.comp hs)) (hC.comp hs))
    (w101003 (Computable.const 1) (hK.comp hs))) (Computable.const (w882403 K))

private theorem w052885 {K C : ℕ → ℕ} (hK : Computable K) (hC : Computable C) :
    Computable (w816018 K C) :=
  w914910 (w264208 hK hC)
    (w598181 (Computable.const (1 + w452801 * w882403 K))
      (w914910 (Computable.const 36) (w598181 Computable.id (Computable.const 1))))

private theorem w398155 {C : ℕ → ℕ} (hC : Computable C) :
    Computable (w768112 C) :=
  w598181 (w598181 (w914910 (Computable.const 104)
    (w889276 (w554224.comp (w598181
      (w914910 (Computable.const 3) Computable.id) (Computable.const 2)))
      (Computable.const 3))) (Computable.const 9)) hC

theorem w207984 : w447600 := by
  intro K C hK hC
  have hS := w052885 hK hC
  have hN := w398155 hS
  exact ⟨hS, hN, w914910 (Computable.const 5) (w598181 hS hN),
    w598181 (Computable.const 1044) hS⟩

end w387988.w304991
