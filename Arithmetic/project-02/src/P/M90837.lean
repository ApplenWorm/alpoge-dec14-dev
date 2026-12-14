import P.M07739
import P.M82499
import P.M31445

open w403962.v724242
namespace w595962.w325710

open v531393

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def w691515 : Prop :=
  ∀ e C, w313156.w299671 e C → ∀ (K : w158202) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (v994059 β δ) →
      (∀ x ∈ w344547 T e C δ b, ∃ A : w440208 K, w085875 b (v994059 β δ) A ∧
        w807485 (x.v377247 β) A) ∧
        ∀ A : w440208 K, w085875 b (v994059 β δ) A → ∃ x ∈ w344547 T e C δ b,
          w807485 (x.v377247 β) A

end w595962.w325710
