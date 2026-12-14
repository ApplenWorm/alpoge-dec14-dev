module
public import P.M60225

@[expose] public section

namespace w439130.w250134.w453766

open NumberField Module
open scoped nonZeroDivisors

def w184954 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ θ : 𝓞 K,
    IntermediateField.adjoin ℚ {(θ : K)} = ⊤ ∧
      house (θ : K) ≤ 2 ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)

def w905763 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (θ : K), IntermediateField.adjoin ℚ {θ} = ⊤ →
    ∀ z : InfinitePlace K → ℂ, (∀ w, w.IsReal → (z w).im = 0) →
    ∃ r : Fin (finrank ℚ K) → ℝ, ∀ w, z w = ∑ i, (r i : ℂ) * w.embedding θ ^ (i : ℕ)

def w447024 : Prop :=
  w905763 → ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (H : ℝ),
    IntermediateField.adjoin ℚ {(θ : K)} = ⊤ → house (θ : K) ≤ H →
    w688964 K (1 + ∑ i ∈ Finset.range (finrank ℚ K), H ^ i)

def w412454 : Prop :=
  w905763 → ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (H : ℝ),
    IntermediateField.adjoin ℚ {(θ : K)} = ⊤ → house (θ : K) ≤ H →
    w598547 K (⌈8 * (1 + ∑ i ∈ Finset.range (finrank ℚ K), H ^ i)⌉₊ ^ finrank ℚ K)

def w683904 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (κ : ℝ), w688964 K κ → w315170 K κ

def w914791 : Prop :=
  ∀ d : ℕ, ∃ c : ℕ, ∀ D : ℕ, 1 ≤ D →
    1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ c * (D : ℝ) ^ c

def w134527 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (M : Submodule (𝓞 K) E) {ι : Type} (b : Basis ι K E),
    M.FG → ∃ n : ℕ, 1 ≤ n ∧ ∀ s ∈ M, ∀ a, IsIntegral ℤ ((n : K) * b.repr s a)

def w681784 : Prop :=
  w134527 → ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E] (N : w613020 K E) (M : Submodule (𝓞 K) E),
    M.FG → Submodule.span K (M : Set E) = ⊤ → Nontrivial E →
    ∃ f ∈ M, f ≠ 0 ∧ ∃ lam : ℝ, 0 < lam ∧ (∀ w, N.toFun w f ≤ lam) ∧
      ∀ s ∈ M, s ≠ 0 → ∃ w, lam ≤ 2 * N.toFun w s

def w143869 : Prop :=
  w134527 → ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E] (M : Submodule (𝓞 K) E) (f : E), M.FG → f ∈ M → f ≠ 0 →
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (I₁ : ℕ),
      (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ a • f ∈ M) ∧ 1 ≤ I₁ ∧
      (I₁ : ℚ) * FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) = 1 ∧
      ∀ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), IsIntegral ℤ ((I₁ : K) * a)

def w090562 : Prop :=
  v492185 → ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (N : w613020 K E) (M : Submodule (𝓞 K) E) (f : E) (lam : ℝ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (I₁ : ℕ), f ≠ 0 → 0 < lam →
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ a • f ∈ M) →
    (I₁ : ℚ) * FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) = 1 →
    (∀ w, N.toFun w f ≤ lam) → (∀ s ∈ M, s ≠ 0 → ∃ w, lam ≤ 2 * N.toFun w s) →
    (I₁ : ℝ) ≤ 2 ^ finrank ℚ K * (discr K).natAbs ∧
      ∀ w, lam ≤ 2 ^ finrank ℚ K * (discr K).natAbs * N.toFun w f

def w766209 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] (N : w613020 K E) (f : E),
    ∃ N' : w613020 K (E ⧸ Submodule.span K {f}),
      (∀ w s, N'.toFun w ((Submodule.span K {f}).mkQ s) ≤ N.toFun w s) ∧
      ∀ w s, ∃ t : K, N.toFun w (s - t • f) ≤ 2 * N'.toFun w ((Submodule.span K {f}).mkQ s)

def w337016 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (N : w613020 K E) (M : Submodule (𝓞 K) E) (Q : ℕ) (f : E) (lam : ℝ),
    w598547 K Q → f ∈ M → (∀ w, N.toFun w f ≤ lam) →
    (∀ s ∈ M, s ≠ 0 → ∃ w, lam ≤ 2 * N.toFun w s) →
    ∀ s ∈ M, s ∉ Submodule.span K {f} → ∀ t : InfinitePlace K → K,
      ∃ w, lam ≤ 4 * Q * N.toFun w (s - t w • f)

def w653097 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (N : w613020 K E) (M : Submodule (𝓞 K) E) (f : E) (κ : ℝ)
    (N' : w613020 K (E ⧸ Submodule.span K {f})) {ι : Type}
    (b' : Basis ι K (E ⧸ Submodule.span K {f})), w688964 K κ → f ∈ M → f ≠ 0 →
    (∀ w s, ∃ t : K, N.toFun w (s - t • f) ≤ 2 * N'.toFun w ((Submodule.span K {f}).mkQ s)) →
    (∀ a, b' a ∈ w427673 M f) →
    ∃ b : Basis (Option ι) K E, b none = f ∧
      (∀ a, (Submodule.span K {f}).mkQ (b (some a)) = b' a) ∧ (∀ o, b o ∈ M) ∧
      ∀ a w, N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f

def w156296 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E]
    (N : w613020 K E) {ι : Type} [Fintype ι] (b : Basis (Option ι) K E)
    (N' : w613020 K (E ⧸ Submodule.span K {b none}))
    (b' : Basis ι K (E ⧸ Submodule.span K {b none})) (w952561 : ι → ℝ) (lam δ C' C'' : ℝ),
    (∀ w s, N'.toFun w ((Submodule.span K {b none}).mkQ s) ≤ N.toFun w s) →
    (∀ a, (Submodule.span K {b none}).mkQ (b (some a)) = b' a) →
    (∀ a, 0 < w952561 a) → 0 < lam → 0 ≤ C' → 0 ≤ C'' →
    (∀ a w s, w (b'.repr s a) ≤ C' * N'.toFun w s / w952561 a) →
    (∀ w, lam ≤ δ * N.toFun w (b none)) → (∀ a w, N.toFun w (b (some a)) ≤ C'' * w952561 a) →
    ∀ w s, w (b.repr s none) ≤ δ * (1 + Fintype.card ι * C' * C'') * N.toFun w s / lam ∧
      ∀ a, w (b.repr s (some a)) ≤ C' * N.toFun w s / w952561 a

def w179528 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (M : Submodule (𝓞 K) E) {ι : Type} [Fintype ι] (b : Basis (Option ι) K E)
    (b' : Basis ι K (E ⧸ Submodule.span K {b none})) (I₁ I' : ℕ),
    (∀ o, b o ∈ M) → (∀ a, (Submodule.span K {b none}).mkQ (b (some a)) = b' a) →
    (∀ a : K, a • b none ∈ M → IsIntegral ℤ ((I₁ : K) * a)) →
    (∀ s ∈ w427673 M (b none), ∀ a, IsIntegral ℤ ((I' : K) * b'.repr s a)) →
    ∀ s ∈ M, ∀ o, IsIntegral ℤ (((I₁ * I' : ℕ) : K) * b.repr s o)

def w302603 : Prop :=
  ∀ d m w380176 c' : ℕ, ∃ c : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ κ C' : ℝ, 1 ≤ κ → κ ≤ w380176 * (D : ℝ) ^ w380176 →
    1 ≤ C' → C' ≤ c' * (D : ℝ) ^ c' →
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤ c * (D : ℝ) ^ c ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ c * (D : ℝ) ^ c

end w439130.w250134.w453766
