module
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def w467041 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def w369295 (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def w126728 (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, w467041 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, w369295 v x

def v818239 (x : Fin n → K) : ℝ := Real.log (w126728 x) / (Module.finrank ℚ K : ℝ)

def w819823 (l : Fin n → K) : ℝ := v818239 (Fin.cons 1 l : Fin (n + 1) → K)

def w224273 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, w819823 (L r)

def w285502 (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def v674267 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + w224273 L + Real.log |(discr K : ℝ)| + Real.log (w285502 T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (w254510 w i) ⬝ᵥ x) / w467041 w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (w461042 v i) ⬝ᵥ x) / w369295 v x

def v249888 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (w254510 w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (w461042 v i)

def w465868 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T w254510 w461042 x ≤ w126728 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * v674267 L T < v818239 x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ v818239 y ≤ A * v674267 L T

def w981469 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, w465868 n R d t A

def w609771 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → w465868 n R d t (A n R d t)

def w244157 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ w609771 fun n R d t => A (n, R, d, t)

def w487686 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T w254510 w461042 x ≤ w126728 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * v674267 L T < v818239 x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ v818239 y ≤ B * (1 + w224273 L)

def w546890 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, w487686 n R d t A (B n)

def w824932 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → w487686 n R d t (A n R d t) (B n)

def w405231 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    w824932 (fun n R d t => A (n, R, d, t)) B

def w646365 (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def w682728 {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + w224273 L + Real.log |(discr F : ℝ)|

def w028134 (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ w646365 x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * w682728 L < Real.log (w646365 x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (w646365 y) ≤ A * w682728 L

def w835405 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, w028134 n R d t A

def w243343 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → w028134 n R d t (A n R d t)

def w780551 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ w243343 fun n R d t => A (n, R, d, t)

end w439130.v447140.v804606
