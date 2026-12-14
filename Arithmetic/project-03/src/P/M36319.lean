module
public import P.M44426

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w763193 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ a b : K, w819823 ![a * b] ≤ w819823 ![a] + w819823 ![b]) ∧
    (∀ (a : K) (i : ℤ), a ≠ 0 → w819823 ![a ^ i] = |(i : ℝ)| * w819823 ![a]) ∧
    (∀ a b : K, w819823 ![a + b] ≤ w819823 ![a] + w819823 ![b] + Real.log 2) ∧
    (∀ (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 → w819823 ![x i / x j] ≤ v818239 x) ∧
    (∀ a : K, a ≠ 0 → (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * w819823 ![a])

def w864935 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (y : Fin k → K), ∑ i, y i = 0 → y ≠ 0 →
    ∃ I : Finset (Fin k), 2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧
      ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def w535036 {K : Type} [Field K] [NumberField K] (u v : K) : ℝ := w655385 ![1, u, v]

def w181555 (A : ℕ → ℕ → ℕ → ℕ) (k d : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def w747671 (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (k : ℕ) (u v : K), u ≠ 0 → v ≠ 0 → ∀ (e : Fin k → ℤ × ℤ), Function.Injective e →
    ∀ c : Fin k → K, c ≠ 0 → ∑ m, c m * u ^ (e m).1 * v ^ (e m).2 = 0 →
      ∃ m m', m ≠ m' ∧
        w819823 ![u ^ ((e m).1 - (e m').1) * v ^ ((e m).2 - (e m').2)] ≤
          ((k : ℝ) ^ 2 / 2) * w535036 u v + ((k : ℝ) ^ 3 + 1) * v818239 c +
            w181555 A k d * (1 + Real.log |(discr K : ℝ)|)

def w479885 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, w518217 A → w747671 A

end w439130.v447140.v804606
