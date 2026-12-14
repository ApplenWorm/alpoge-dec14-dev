import P.M07739
import P.M82499
import P.M31445
import P.M64153

open w403962.v724242 w403962.v050459 w403962.w732699
namespace w595962.w325710

open Finset v531393

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def w978373 : Prop :=
  ∀ e C, w313156.w299671 e C → ∀ (K : w158202) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (v994059 β δ) →
      (∀ x ∈ w174425 T δ e C b, ∃ A : w440208 K, w085875 b (v994059 β δ) A ∧
        w807485 (x.v377247 β) A) ∧
        (∀ A : w440208 K, w085875 b (v994059 β δ) A → ∃ x ∈ w174425 T δ e C b,
          w807485 (x.v377247 β) A) ∧
          ∀ x ∈ w174425 T δ e C b, ∀ y ∈ w174425 T δ e C b, ∀ A B : w440208 K,
            w807485 (x.v377247 β) A → w807485 (y.v377247 β) B → w926949 A B → x = y

end w595962.w325710
