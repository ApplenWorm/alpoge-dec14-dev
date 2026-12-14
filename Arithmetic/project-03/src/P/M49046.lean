module
public import P.M39135

@[expose] public section

noncomputable section
namespace w387988.w610544
open Finset Fintype

def w527779 : Prop := ∀ (K ι : Type) [Fintype ι] (A : Finset K) (Z : Finset (ι → K)) (L : ℝ),
  ((∀ z ∈ Z, ∀ i, z i ∈ A) → (∀ b, v056680 A b → v668546 b Z ≤ L) → w557413 A Z L) ∧
  (w557413 A Z L → 0 ≤ L → ∀ b, v056680 A b → ∀ (I : Finset ι) (Y : Finset K), Y ⊆ A →
    (∀ z ∈ Z, ∀ i ∈ I, z i ∈ Y) → v668546 b Z ≤ L * √(v333875 b Y) ^ #I)

def w925949 : Prop := ∀ (K : Type) [AddCommGroup K] (A : Finset K),
  v475981 2 A 1 ∧ ∀ n, ∃ M, v475981 n A M ∧ ∀ M', v475981 n A M' → M ≤ M'

def v398232 : Prop := ∀ (K κ : Type) [AddCommGroup K] [Fintype κ] (A : Finset K) (M : ℝ), (∀ u ∈ A, -u ∈ A) →
  v475981 (2 * card κ) A M → ∀ b : κ → K → ℝ, (∀ i u, 0 ≤ b i u) → ∀ T : Finset K,
    ∑ s ∈ T, v701863 A b s ^ 2 ≤ M * ∏ i, v296260 (b i) A

def w218700 : Prop := ∀ (K ι : Type) [AddCommGroup K] [Fintype ι] (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  (∀ u ∈ A, -u ∈ A) → card ι = 2 * l → v475981 (2 * l) A M → v475981 (2 * l - 2) A M₀ →
  ∀ (τ : Finset ι) (i : ι) (Z : Finset (ι → K)), #τ = l → i ∈ τ → w445153 A Z →
    ((∀ (σ : K) (U : Finset K), (∀ u ∈ U, ∃ z ∈ Z, ∑ j ∈ τ, z j = σ ∧ z i = u) → #U ≤ B) →
      w557413 A Z √(B * M₀ * M)) ∧ ((∀ z ∈ Z, ∑ j ∈ τ, z j = 0) → w557413 A Z √(M₀ * M))

open Classical in
def w675371 : Prop := ∀ (α ι C : Type) [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ : (ι → α) → ℝ) (M θ : ℝ) (m : (ι → α) → ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → ∑ c, ω c = 1 → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < θ → (∀ z ∈ Z, ∀ i, z i ∈ A) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) →
  ∑ z ∈ Z, φ z * max 0 ((1 - ∑ c with ∃ i, χ c (z i) ≠ χ c (z i₀), ω c) ^ m z -
    θ⁻¹ * ∑ u ∈ A, μ u * (1 - w194821 ω χ u (z i₀)) ^ m z) ≤ M * θ * ∑ u ∈ A, μ u

def v023864 : Prop := ∀ (α ι C : Type) [Fintype ι] [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ D : (ι → α) → ℝ) (M : ℝ) (n : ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < n → ∑ u ∈ A, μ u ≤ n →
  (∀ z ∈ Z, (∀ i, z i ∈ A) ∧ 0 < D z ∧ ∑ i, w194821 ω χ (z i) (z i₀) ≤ D z ∧
    ∑ u ∈ A with w194821 ω χ u (z i₀) ≤ 512 * n ^ 2 * D z, μ u ≤ 1 / (128 * n)) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) → ∑ z ∈ Z, φ z ≤ M / 4

def v748001 : Prop := ∀ (α : Type) (d : α → α → ℝ) (μ : α → ℝ) (θ : ℝ) (A : Finset α),
  (∀ x ∈ A, ∀ y ∈ A, d x y = d y x ∧ ∀ u ∈ A, d x y ≤ d x u + d u y) → (∀ u, 0 ≤ μ u) → 0 < θ →
    ∃ O ⊆ A, θ * #O ≤ ∑ u ∈ A, μ u ∧ ∀ x ∈ A, ∀ r : ℝ, θ ≤ ∑ u ∈ A with d u x ≤ r, μ u → ∃ o ∈ O, d x o ≤ 2 * r

def w164579 : Prop := ∀ (K : Type) [Field K] (X : v421866 K) (A : Finset K), (∀ u ∈ A, u ≠ 0) →
  ∃ (C : Type) (_ : Fintype C) (ω : C → ℝ) (χ : C → K → Bool), (∀ c, 0 ≤ ω c) ∧
    ∀ u ∈ A, ∀ u' ∈ A, w194821 ω χ u u' = X.size (u / u')

def w122520 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (z : ι → K), (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  ∀ p a, (∃ b ≠ a, v121985 (X.val p) (z b) ≤ v121985 (X.val p) (z a)) ∧ ∃ b ≠ a, v121985 (X.val p) (z a) ≤ v121985 (X.val p) (z b)

def w650212 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (z : ι → K), 2 ≤ card ι → (∀ i, z i ∈ X.Γ) →
  ∑ i, z i = 0 → ∃ I : Finset ι, #I = 2 ∧ ∀ i ∈ I, X.v563674 z ≤ (card ι : ℝ) ^ 2 * X.size (z i)

def w263866 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) → ∀ p a b,
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, |v121985 (X.val p) (z a) - v121985 (X.val p) (z b)| ≤
      2 * w161648 (X.val p) (z i / ∑ j ∈ τ, z j) (z i * X.w199037 (∑ j ∈ τ, z j))

def w567882 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) →
  ∀ S p a b, #{i | v121985 (X.val p) (z i) ≠ 0} ≤ 2 → |v121985 (X.val p) (z a) - v121985 (X.val p) (z b)| ≤
    ∑ τ ∈ powersetCard l univ, ∑ i ∈ τ, X.w464261 S (∑ j ∈ τ, z j) (z i) p

def w870039 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (l ρ r : ℕ) (z : ι → K) (i₀ : ι) (V : ℝ)
  (S : Finset X.P), 2 ≤ l → card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  4 * ρ * (2 * l) ^ 5 * 2 ^ (2 * l) ≤ r → 0 < V → V ≤ ρ * X.w946033 (z i₀) z →
    (∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.w889337 S I z) ∨
      ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.w917848 S (∑ j ∈ τ, z j) (z i)

def w070577 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (A : Finset K) (r t : ℕ) (M V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), v475981 (card ι) A M → v056680 A b → w445153 A Z → 0 < V →
  0 < t → (∀ p ∉ S, v333875 b {u ∈ A | X.size u < 2 * V ∧ v121985 (X.val p) u ≠ 0} ≤ 1 / t ^ 2) →
  (∀ z ∈ Z, X.v563674 z < 2 * V ∧ ∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.w889337 S I z) →
    v668546 b Z ≤ 2 * (card ι : ℝ) ^ 3 * r / t * M * v333875 b (X.w173384 A r V)

def w238308 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (A : Finset K) (l r q B : ℕ) (M M₀ V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.w192698 A l q B M M₀ → card ι = 2 * l → v056680 A b →
  w445153 A Z → 1 ≤ V → (2 * l) ^ 2 ≤ r → r ≤ q → ∑ p ∈ S, X.w p ≤ q * V →
  (∀ z ∈ Z, w482626 l z ∧ V ≤ X.v563674 z ∧ X.v563674 z < 2 * V ∧
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.w917848 S (∑ j ∈ τ, z j) (z i)) →
    v668546 b Z ≤ (2 * l : ℕ) ^ 3 * 2 ^ (2 * l) * √(B * M₀ * M) * v333875 b (X.w173384 A r V)

def w315355 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ V : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.w192698 A l q B M M₀ → card ι = 2 * l →
  w925924 (2 * l) ρ r t q → v056680 A b → w445153 A Z → 1 ≤ V →
  (∀ z ∈ Z, w482626 l z ∧ V ≤ X.v563674 z ∧ X.v563674 z < 2 * V ∧ V ≤ ρ * X.w946033 (z i₀) z) →
    v668546 b Z ≤ w989985 (2 * l) r t B M M₀ * v333875 b (X.w173384 A r V)

def w106374 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.w192698 A l q B M M₀ → card ι = 2 * l →
  w925924 (2 * l) ρ r t q → v056680 A b → w445153 A Z →
  (∀ z ∈ Z, w482626 l z ∧ 2 * X.v563674 z ≤ ρ * (1 + X.w946033 (z i₀) z)) →
    v668546 b Z ≤ √(B * M₀ * M) + w989985 (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def w289359 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : v421866 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.w192698 A l q B M M₀ → card ι = 2 * l →
  w925924 (2 * l) ρ r t q → v056680 A b → w445153 A Z → ∀ o ∈ X.Γ,
  (∀ z ∈ Z, w482626 l z ∧ 2 * X.w946033 o z ≤ ρ * (1 + X.w946033 (z i₀) z)) →
    v668546 b Z ≤ √(B * M₀ * M) + w989985 (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def w626514 : Prop := ∀ n : ℕ, 4 ≤ n → w925924 n (2050 * n ^ 3) (2 ^ (10 * n)) (2 ^ (26 * n)) (2 ^ (60 * n)) ∧
  1024 * n ^ 6 * 2 ^ (10 * n) * (2 ^ (10 * n) + 2) ≤ 2 ^ (26 * n) ∧
  2 ^ n + 128 * n ^ 2 * (1 + n ^ 4 * 2 ^ n * (2 ^ (10 * n) + 2)) ≤ 2 ^ (26 * n)

def w615578 : Prop := ∀ (K : Type) [Field K] (X : v421866 K) (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  X.w192698 A l (2 ^ (120 * l)) B M M₀ → 1 ≤ B → v475981 (2 * l) A (M / 2 + 2 ^ (52 * l) * √(B * M₀ * M))

def w728443 : Prop := ∀ (K : Type) [Field K] (X : v421866 K) (A : Finset K) (l B : ℕ), (∀ u ∈ A, u ∈ X.Γ) →
  (∀ u ∈ A, -u ∈ A) → 1 ≤ l → 1 ≤ B → X.w133511 (2 ^ (120 * l)) B → v475981 (2 * l) A ((2 ^ (120 * l) * B) ^ l : ℕ)

def w968281 : Prop := v398232 → w218700
def w743711 : Prop := w675371 → v023864
def w449316 : Prop := w122520 → w650212
def w430885 : Prop := w122520 → w567882
def w948294 : Prop := w263866 → w567882 → w870039
def w642028 : Prop := w527779 → w070577
def w800586 : Prop := w527779 → w218700 → w650212 → w238308
def w406203 : Prop := w870039 → w070577 → w238308 → w315355
def w043738 : Prop := w527779 → w218700 → w315355 → w106374
def w892177 : Prop := w106374 → w289359
def w289137 : Prop := w527779 → w218700 → v023864 → v748001 → w164579 → w626514 → w289359 → w615578
def w152138 : Prop := w925949 → w615578 → w728443

end w387988.w610544
