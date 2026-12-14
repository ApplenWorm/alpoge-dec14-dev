import P.M40271

namespace w595962.w325710

open w807688

def w940469 : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : w870640) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (v994059 β δ) →
      ∀ x ∈ w344547 T e C δ b, ∃ A : w589644 K, w085875 b (v994059 β δ) A ∧ w807485 (x.v377247 β) A

theorem w403414 : w940469 := fun _ _ _ _ _ _ _ table _ b δ₀ int => (w537873 table δ₀ int _ b).1

end w595962.w325710
