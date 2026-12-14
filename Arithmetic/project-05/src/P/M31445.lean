import P.M79665
import P.M27302
import P.M34665

open w403962.v724242 w403962.v050459 w403962.w732699
namespace w595962.w325710

open Finset Matrix v531393

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def v547797 (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (w363232 n)) :=
  (Nat.rfind fun B => Part.some (decide (w496151 T H B fun _ => True))).map (w671104 T δ b k H)

def w478641 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (w363232 n)) :=
  let S := w385343 (b + n) (w175247 T δ b) E
  let k := (w657636 (b + n) S).factorial
  v547797 T δ b k (w966917 (b + n) (w175247 T δ b) S + 2 * w019135 b k ^ 2)

def w417359 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (w363232 n)) :=
  w478641 T (w072227 e C (b + n)) δ b

noncomputable def v994059 {K : w158202} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : w687479 :=
  (∑ i, v i • β i : K)

noncomputable def w363232.v377247 {K : w158202} (β : Module.Basis (Fin n) ℚ K) (x : w363232 n) :
    w965667 :=
  (x.1.map (v994059 β), x.2.map (·.map (Prod.map (v994059 β) id)))

end w595962.w325710
