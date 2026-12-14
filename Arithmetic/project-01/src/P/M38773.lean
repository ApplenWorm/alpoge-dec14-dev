import P.M72746
import P.M28204

namespace w595962.w325710

open w807688 v531393

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def w685768 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (w363232 n) :=
  let S := w385343 (b + n) (w175247 T δ b) E
  let k := (w657636 (b + n) S).factorial
  let H := w966917 (b + n) (w175247 T δ b) S + 2 * w019135 b k ^ 2
  w671104 T δ b k H (w929288 T H)

def w344547 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (w363232 n) :=
  w685768 T (w072227 e C (b + n)) δ b

def w691515 : Prop := ∀ e C, w313156.w299671 e C → ∀ (K : w870640) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (v994059 β δ) →
      (∀ x ∈ w344547 T e C δ b, ∃ A : w589644 K, w085875 b (v994059 β δ) A ∧ w807485 (x.v377247 β) A) ∧
        ∀ A : w589644 K, w085875 b (v994059 β δ) A → ∃ x ∈ w344547 T e C δ b, w807485 (x.v377247 β) A

end w595962.w325710
