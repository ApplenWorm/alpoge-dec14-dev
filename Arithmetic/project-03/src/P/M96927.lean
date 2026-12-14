module
public import P.M36319

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w321066 {K : Type} [Field K] [NumberField K] (a : K) : ℝ := w819823 ![a]

def w991715 {K : Type} [Field K] [NumberField K] (u w : K) : ℝ := w655385 ![1, u, w]

def w155961 {K : Type} [Field K] [NumberField K] (a : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) /
    (Module.finrank ℚ K : ℝ)

def w276392 (A : ℕ → ℕ → ℕ → ℕ) (d k : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def w819183 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (a : K),
    w321066 a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
    v818239 x = Height.logHeight x / (Module.finrank ℚ K : ℝ)

def w747089 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    w321066 (a * b) ≤ w321066 a + w321066 b ∧
      w321066 (a + b) ≤ w321066 a + w321066 b + Real.log 2

def w263383 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (i : ℤ), w321066 (a ^ i) = |(i : ℝ)| * w321066 a

def w548501 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 →
    w321066 (x i / x j) ≤ v818239 x

def w449740 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K), a ≠ 0 → w155961 a ≤ 2 * w321066 a

def w867351 : Prop := w747089 ∧ w263383 ∧ w548501 ∧ w449740

def w759252 : Prop := w819183 → w747089
def w174042 : Prop := w819183 → w263383
def w130622 : Prop := w819183 → w548501
def w103216 : Prop := w819183 → w449740

def w613907 (A : ℕ → ℕ → ℕ → ℕ) : Prop := w518217 A → w747671 A

def w984065 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, w763193 → w864935 → w613907 A

end w439130.v447140.v804606
