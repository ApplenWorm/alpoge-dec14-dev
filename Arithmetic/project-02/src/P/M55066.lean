import P.M74154
import P.M09223

namespace w439130.w906888.v033979
open E

def w397788 (n : ℕ) : ℕ := 12000 * n * (E.w969710.v533259 n * 530) ^ 2
def w700570 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ w397788 n
def w223586 (n a k : ℕ) : ℕ := w700570 n (2 * k * w497490.w472919 (a ^ 2) a (20 * k ^ 4))
def w009727 (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (w564828.w783123 a a n k) + 1) * w564828.w783123 a a n k
theorem w582143 : Function.Injective w397788 :=
  (strictMono_nat_of_lt_succ fun n => by
    have h : E.w969710.v533259 n * 530 ≤ E.w969710.v533259 (n + 1) * 530 := by
      unfold E.w969710.v533259 w487940
      omega
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h 2)
      (pow_pos (by unfold E.w969710.v533259; omega) 2)).injective

end w439130.w906888.v033979

noncomputable section
namespace w439130.w906888.v033979
open NumberField Module

def v538031 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  max (C * (1 + Real.log (finrank ℚ F)) ^ E) (w399445 (Function.invFun w397788 E) F)

theorem w332781 {n C : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} : v538031 (w397788 n) C F ≤ J ↔
    C * (1 + Real.log (finrank ℚ F)) ^ w397788 n ≤ J ∧ w399445 n F ≤ J := by
  rw [v538031, Function.leftInverse_invFun w582143 n, max_le_iff]

def w731778 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : w673368) (J : ℝ), T.v855993 → w184612 T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → v538031 E (B T.k) F ≤ J → w196341 F T (B T.k) J

end w439130.w906888.v033979
