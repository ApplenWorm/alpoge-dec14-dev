module
public import P.M71087
public import P.M82356

@[expose] public section

namespace w387988

open w351061 NumberField IsDedekindDomain Module

def w191459 : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → c ≤ ht x

def w731536 : Prop := w439130.w759970.v286976 → w191459

def w359190 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def w253584 : Prop := w838212 1 → w359190

def w218179 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def w528544 : Prop := w838212 1 → w218179

def w229430 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Finset F) (x : F), (∀ z ∈ s, z ≠ 0) → x ≠ 0 →
    x ≠ 1 → (∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) →
      ∃ z ∈ s, v.valuation F z ≠ 1) →
    w647290 x ≤ 2 * ∑ z ∈ s, ht z

def w673777 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def w351317 : Prop :=
  w229430 → w439130.w759970.v647082 → w191459 → w838212 1 → w673777

def w165859 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] (z : K),
    ht (algebraMap K F z) = ht z

def w817482 : Prop := w165859 → w673777 → w218179

def w801445 : Prop := w673777 → w359190

end w387988
