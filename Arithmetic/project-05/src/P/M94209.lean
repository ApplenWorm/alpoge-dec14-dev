module
public import P.M67565
public import P.M43313

@[expose] public section

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module Height w408040.w064542

def w835178 : Prop :=
  ∀ (K : Type) [Field K] (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K),
    (∀ p, (w352313 z y p).IsHomogeneous 1) ∧
      (LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) →
        ∀ j, (X j : MvPolynomial (Fin q) K) ∈ Submodule.span K (Set.range (w352313 z y)))

def w897731 : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (α : Type) [Finite α] (ω : α → MvPolynomial (Fin q) K),
    (∀ a, (ω a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) →
    ∃ N₀ : ℕ, ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N₀ → g ∈ Ideal.span (Set.range ω)

def w259326 : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) K), (∀ b, (e b).IsHomogeneous N) →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) →
    ∃ w996693 : w420116 q N → β, (w996708 (e ∘ w996693)).det ≠ 0

def w815601 : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ), finrank K (homogeneousSubmodule (Fin q) K N) = Fintype.card (w420116 q N) ∧
    ∀ (G : Matrix (Fin q) (Fin q) K) (e : w420116 q N → MvPolynomial (Fin q) K), (∀ k, (e k).IsHomogeneous N) →
      (w996708 fun k => subst G (e k)).det = LinearMap.det (w185053 G N) * (w996708 e).det

def w493447 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ) (e : w420116 q N → MvPolynomial (Fin q) K),
    v (w996708 e).det ≤ ∏ k, w681076 v (e k) ∧
      (IsNonarchimedean v → v (w996708 e).det ≤ ∏ k, w021005 v (e k))

def w190725 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (σ α : Type) (s : Finset α) (f : α → MvPolynomial σ K),
    w681076 v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w681076 v (f i) ∧
      (IsNonarchimedean v → w021005 v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w021005 v (f i))

def w621356 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) (q : ℕ) (z : κ → K) (y : Fin q → κ → K) (b : κ),
    (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ v (z b)) → ∀ p,
      w681076 v (w352313 z y p) ≤ 2 * q * v (z b) ^ 2 ∧
        (IsNonarchimedean v → w021005 v (w352313 z y p) ≤ v (z b) ^ 2)

def w675558 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K)
    (μ : κ → K) (b : κ), LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) → (∀ l, μ l ≠ 0) → μ b = z b →
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ v (μ l)) ∧
      1 ≤ v G.det * ⨆ I : Fin (q + 1) → κ, v (w408040.w078202 z y I) / ∏ t, v (μ (I t))

def w739761 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (L : ℝ) (α β γ δ₁ δ₂ δ₃ : ℕ) (ι κ₁ κ₂ κ₃ : Type) [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] [Fintype κ₃] (u w : F) (Z : ι → F) (P₁ : κ₁ → F) (P₂ : κ₂ → F) (P₃ : κ₃ → F), 1 ≤ L → u ≠ 0 →
    w ≠ 0 → Z ≠ 0 →
    (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      L * v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    β * logHeight Z ≤ δ₁ * logHeight P₁ + δ₂ * logHeight P₂ + δ₃ * logHeight P₃ + finrank ℚ F * Real.log L

def v786994 : Prop :=
  ∀ (q k m N₀ : ℕ) (h S K₁ K₂ : ℝ), 0 < m →
    (∀ a : ℕ, 0 < a → ((q + 1 : ℝ) + q * ((a * k : ℝ) - 2 * N₀) / (N₀ + a * m)) * h ≤
      S + q * a / (N₀ + a * m) * K₁ + q * N₀ / (N₀ + a * m) * K₂) →
    (q + 1 + q * k / m : ℝ) * h ≤ S + q / m * K₁

def w913195 : Prop :=
  ∀ n q m : ℕ, 0 < m → q ≤ n → m ≤ n → (q / m : ℝ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) ≤ 8 * (n + 1) ^ 3

end w439130.v861911.w063824
