module
public import Mathlib

@[expose] public section

namespace w439130.w250134.w453766

open NumberField Module
open scoped nonZeroDivisors

structure w613020 (K : Type*) [Field K] [NumberField K] (E : Type*) [AddCommGroup E]
    [Module K E] where
  toFun : InfinitePlace K → E → ℝ
  add_le : ∀ w s t, toFun w (s + t) ≤ toFun w s + toFun w t
  smul : ∀ w (a : K) s, toFun w (a • s) = w a * toFun w s
  bounded : ∀ (f : Module.Dual K E) (w : InfinitePlace K), ∃ C : ℝ, ∀ s, w (f s) ≤ C * toFun w s

namespace w613020

variable {K : Type*} [Field K] [NumberField K]

noncomputable def w465175 : w613020 K K where
  toFun w s := w s
  add_le w s t := AbsoluteValue.add_le _ s t
  smul w a s := by simp
  bounded f w := by
    refine ⟨w (f 1), fun s => ?_⟩
    have hf : f s = s * f 1 := by
      rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hf, map_mul, mul_comm]

end w613020

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]
  [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]

def w707386 {ι : Type*} (N : w613020 K E) (M : Submodule (𝓞 K) E) (b : Basis ι K E)
    (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ) : Prop :=
  (∀ a, b a ∈ M) ∧ (∀ a, 0 < lam a) ∧ 1 ≤ N₀ ∧
    (∀ s ∈ M, ∀ a, IsIntegral ℤ ((N₀ : K) * b.repr s a)) ∧
    (∀ a w, lam a / C ≤ N.toFun w (b a) ∧ N.toFun w (b a) ≤ C * lam a) ∧
    ∀ a w s, w (b.repr s a) ≤ C * N.toFun w s / lam a

def w427673 (M : Submodule (𝓞 K) E) (f : E) :
    Submodule (𝓞 K) (E ⧸ Submodule.span K {f}) :=
  M.map ((Submodule.span K {f}).mkQ.restrictScalars (𝓞 K))

variable (K) in
def w688964 (κ : ℝ) : Prop :=
  ∀ t : InfinitePlace K → K, ∃ α : 𝓞 K, ∀ w : InfinitePlace K, w (t w - α) ≤ κ

variable (K) in
def w598547 (Q : ℕ) : Prop :=
  ∀ t : InfinitePlace K → K, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ α : 𝓞 K,
    ∀ w : InfinitePlace K, w (q * t w - α) ≤ 1 / 4

variable (K) in
def w315170 (κ : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ a : 𝓞 K, ∃ b : 𝓞 K, (m : 𝓞 K) ∣ a - b ∧ house (b : K) ≤ m * κ

end w439130.w250134.w453766
