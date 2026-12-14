import P.M37060
import P.M93063
import P.M60333
import P.M68327

noncomputable section
namespace w439130.v810589
open w357961 MvPolynomial NumberField Height Module w351061 V V.v756704
open w439130.w966260.Core (v827334)

def w215833 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def w740735 : Prop := v075287 → w839990 → w215833

def w377795 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B)
  (l D c W A : ℕ), 0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B), finrank ℚ F = d → (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → v943885 Φ B s) (b' : FinitePlace F → v943885 Φ B s),
      (∀ j, ht (u j : F) ≤ C * (1 + ∑ f, logHeight₁ (v f) + Real.log |(discr F : ℝ)|)) ∧
      (∀ w, (a' w).v732368 l c W A ∧ ∀ i, w ((a' w).w719260 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).v732368 l c W A ∧ ∀ i, w ((b' w).w719260 𝓜 v u i) ≤ 1) ∧
      l * w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + 1) ≤
        w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a' b'
def w306185 : Prop :=
  w124178 → w839990 → w215833 → w486023 → w037438 → w377795

def w885530 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    w072041 𝓜 I → w233324 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e M : ℕ,
    ∀ (𝒞 : Set (v943885 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → w787351 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → v943885 Φ B s) (b : FinitePlace F → v943885 Φ B s),
          1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C' * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 →
          (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).w719260 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).w719260 𝓜 v u i) ≤ 1) →
          d * J + M * Real.log |(discr F : ℝ)| ≤ w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a b →
          w739731 e (r * J) t
def w886477 : Prop :=
  v621234.w456965 → w641554 → w124178 → (w478312 fun _ _ _ => True) → w885530

def w315404 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → w072041 𝓜 I → w233324 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ, ∀ d : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 ≤ ρ * J →
          w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b → w739731 e (r * J) t
def w404662 : Prop :=
  w679521 → w885530 → w711889 → w377795 → v665907.w472291 → w315404

def w609181 : Prop := ∀ (X : v386368), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, w693344 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ,
      ∀ d : ℕ, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : v294081 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          w739731 e (c * J) fun i => z.val (X.T i)
def w162949 : Prop := w972680.w016441 → w315404 → w609181

def w382644 : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.w965591 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (M : ℕ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : v294081 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + M * Real.log |(discr F : ℝ)| + C
def w417162 : Prop := w866641 → v910554 → w609181 → w382644

def w705758 : Prop := w382644 → w656731
def w503251 : Prop := v861911.w691799 → w382644 →
  ∃ (e B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), v861911.w017512 True Set.univ e (fun n _ => B n) C

end w439130.v810589
