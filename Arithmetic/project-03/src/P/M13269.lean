module
public import P.M81242

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix Height w439130.V.w564828
open w439130.w966260.w930355 (v721114)
open Fintype (card)

def w399214 : Prop := w311652 → w573378 → v834387 → ∀ (𝒢 : Germ ℚ) (a X L : ℕ)
  (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β] (f : ι → 𝒢.K)
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.w131981 a X L 2 →
  𝒢.v502187 a X L f → 𝒢.v185676 X L v u → (∀ i l, v i (f l) = 0) →
  LinearIndependent ℚ (𝒢.w581994 u f).row →
    ∃ (I : β → ι) (P : ι → MvPolynomial (Option β) ℤ), Function.Injective I ∧
      (Matrix.of fun b c => 𝒢.w581994 u f b (I c)).det ≠ 0 ∧ AlgebraicIndependent ℚ (f ∘ I) ∧
      ∀ l, v721114 X (size (L + w353121 a 2)) (P l) ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) (P l) = 0 ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
          (pderiv none (P l)) ≠ 0 ∧
        ∀ b, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv none (P l)) * 𝒢.w581994 u f b l +
          ∑ c, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv (some c) (P l)) * 𝒢.w581994 u f b (I c) = 0

def w430341 : Prop := ∀ K k g κ m T : ℕ, One.w333998 K k g κ m T →
  ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (X : ℕ)
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (V : Matrix σ (σ ⊕ ν) ℚ) (J : ℝ),
  0 < card σ → 0 < card ν → card σ + card ν ≤ K → 2 ≤ X →
  (∀ i, v721114 X g (ρ i) ∧ aeval x (ρ i) = 0) → aeval x (w439130.V.v817492.v882934 ρ) ≠ 0 →
  (∀ l, x l ≠ 0) → (∀ a b, V a (.inl b) = if a = b then 1 else 0) →
  (∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0) → (T : ℝ) * Real.log X ≤ J →
  ∑ l, logHeight₁ (x l) ≤ K * J → One.w360535 x V (J / k) →
    w439130.w966260.Core.v667774 κ m J (x ∘ Sum.inl)

def w975392 : Prop := One.w885023 → w702182 → w430341 → ∀ (a X L m : ℕ) (J : ℝ)
  (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β] (x : ι → ℚ) (U : Matrix β ι ℚ) (I : β → ι)
  (P : ι → MvPolynomial (Option β) ℤ), 0 < a → a ≤ 2 ^ L → card ι ≤ a → 2 ≤ X → 0 ≤ J →
  (∀ l, x l ≠ 0) → ∑ l, logHeight₁ (x l) ≤ a * J → Function.Injective I →
  (Matrix.of fun b c => U b (I c)).det ≠ 0 →
  (∀ l, v721114 X (size L) (P l) ∧ aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (P l) = 0 ∧
    aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0 ∧
    ∀ b, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) * U b l +
      ∑ c, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv (some c) (P l)) * U b (I c) =
        0) →
  (((m + 2) ^ 2 ^ 2 ^ One.w289288 (2 * a + 1) a L : ℕ) : ℝ) * Real.log X ≤ J →
  w950587 x (w217348 ι) U (J / a) → w439130.w966260.Core.v667774 (size (One.w289288 (2 * a + 1) a L)) m J (x ∘ I)

def w214474 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (g : 𝒢.K),
  g ∈ 𝒢.z.A → g ≠ 0 → 𝒢.z.val g = 0 → v686540 X L 𝒢.T g →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ p.totalDegree ≤ size L ∧
      (∀ e, (p.coeff e).natAbs ≤ X ^ size L) ∧ aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def w873870 : Prop := w311652 → w214474 → ∀ (𝒢 : Germ ℚ) (a X L n L' m : ℕ)
  (J : ℝ) (β : Type) [Fintype β] (y : β → 𝒢.K) (H : MvPolynomial β ℤ), 𝒢.s ≤ a → card β ≤ a →
  a ≤ L → L ≤ n → n + w353121 a 1 ≤ L' → 2 ≤ X → (∀ b, 𝒢.w799124 X L (y b)) →
  AlgebraicIndependent ℚ y → H ≠ 0 → w439130.v665907 (size n) (2 * (m + 1) * size (n + w353121 a 1)) J H →
  aeval (𝒢.z.val ∘ y) H = 0 →
  ((m * size (n + w353121 a 1) : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2 →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ w439130.v665907 (size L') m J p ∧
      aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def w493032 : Prop := ∀ (a L m X : ℕ) (J : ℝ), 0 < a → a ≤ L → 2 ≤ X →
  (((m + 2) ^ size (w353121 a 9 * L) : ℕ) : ℝ) * Real.log X ≤ J →
  One.w289288 (2 * a + 1) a (L + w353121 a 2) + w353121 a 1 ≤ w353121 a 9 * L ∧
  L + w353121 a 2 ≤ One.w289288 (2 * a + 1) a (L + w353121 a 2) ∧ a ≤ 2 ^ (L + w353121 a 2) ∧
  (((2 * (m + 1) * size (One.w289288 (2 * a + 1) a (L + w353121 a 2) + w353121 a 1) + 2) ^
    2 ^ 2 ^ One.w289288 (2 * a + 1) a (L + w353121 a 2) : ℕ) : ℝ) * Real.log X ≤ J ∧
  ((m * size (One.w289288 (2 * a + 1) a (L + w353121 a 2) + w353121 a 1) : ℕ) : ℝ) *
    (Real.log X + a * 2 ^ (One.w289288 (2 * a + 1) a (L + w353121 a 2) + 1)) ≤ J / 2

end w439130.V.w121505
