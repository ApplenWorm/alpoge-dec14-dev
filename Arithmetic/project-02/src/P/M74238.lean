import P.M46351
import P.M62001
import P.M30736
import P.M90837

open w403962.v724242
namespace w595962.w325710

open v531393

theorem w537873 {n : ℕ} {K : w158202} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k,
      T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (v994059 β δ)) (E b : ℕ) :
    (∀ x ∈ w685768 T E δ b, ∃ A : w440208 K, w085875 b (v994059 β δ) A ∧
      w807485 (x.v377247 β) A) ∧
      (v992012 (b + n) (w175247 T δ b) (w385343 (b + n) (w175247 T δ b) E) →
        ∀ A : w440208 K, w085875 b (v994059 β δ) A → ∃ x ∈ w685768 T E δ b,
          w807485 (x.v377247 β) A) := by
  unfold w685768
  generalize w385343 (b + n) (w175247 T δ b) E = S
  exact (w334120 table δ₀ int (Nat.factorial_ne_zero _) (w892730 _ S)
    (w158024 table)
    (fun p _ ι l => (w454943 table δ₀ int p ι l).2) b (w020446 table _)).imp
      (w930167 int (w892730 _ S)) fun q bound =>
        w818266 table δ₀ int bound rfl rfl q

theorem w207492 : w691515 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (w537873 table δ₀ int _ b).imp_right fun q => q (w124117 e C h _ _ _ le_rfl)

end w595962.w325710
