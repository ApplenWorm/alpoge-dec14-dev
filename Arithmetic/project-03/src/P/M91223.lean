import P.M47429

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open MvPolynomial NumberField Module Matrix Height w439130.V.v817492 w439130.V.w618655 w439130.V.w121505
open Fintype (card)

def w908360 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (σ : Type) [Fintype σ] (d a : ℕ)
  (c : σ × Fin d → 𝒢.K), card σ + d ≤ a → (∀ k, 𝒢.T k ∈ Set.range c) → 𝒢.s ≤ a ^ 2 ∧ card σ * d ≤ a ^ 2

def w792970 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (κ γ : Type) (e : κ → Fin 𝒢.s) (y : γ → 𝒢.K),
  Function.Injective e → (∀ k, 𝒢.T (e k) ∈ Set.range y) → LinearIndependent F (𝒢.w581994 (𝒢.D ∘ e) y).row

def w527279 : Prop := w311652 → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
  (ε : 𝒢.v938478 𝒢') (X L : ℕ), Function.Surjective ε.e → 2 ≤ X →
    𝒢'.v185676 X L (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def w085139 : Prop := w311652 → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F₀] [Algebra F₀ F]
  (𝒢 : Germ F₀) (𝒢' : Germ F) (ε : 𝒢.v938478 𝒢') (a X L : ℕ) (ι : Type) (g : ι → 𝒢.K), 𝒢.w131981 a X L 2 →
  (∀ l, 𝒢.w799124 X L (g l)) → (∀ l, 𝒢'.z.val (ε.j (g l)) = algebraMap F₀ F (𝒢.z.val (g l))) ∧
    𝒢'.w581994 (𝒢'.D ∘ ε.e) (ε.j ∘ g) = (𝒢.w581994 𝒢.D g).map (algebraMap F₀ F)

def w928414 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (γ : Type) (c : γ → 𝒢.K) (P : MvPolynomial γ ℤ),
  (∀ k, c k ∈ 𝒢.z.A) → aeval c P ∈ 𝒢.z.A ∧ 𝒢.z.val (aeval c P) = aeval (𝒢.z.val ∘ c) P ∧
    ∀ (K' : Type) [Field K'] (j : 𝒢.K →+* K'), j (aeval c P) = aeval (j ∘ c) P

def w206330 : Prop := w731405 → ∀ (γ : Type) [Fintype γ] (N g A : ℕ) (τ : Fin N → MvPolynomial γ ℤ)
  (y : γ → ℚ) (J : ℝ), (∀ l, v992012 g (τ l)) → (∀ k, logHeight₁ (y k) ≤ 2 * J) → 1 ≤ J → N ≤ 2 * g →
    2 * g * g * (1 + 2 * card γ) ≤ A → ∑ l, logHeight₁ (aeval y (τ l)) ≤ A * J

def w371569 : Prop := w311652 → w967228 → ∀ (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ), 𝒢.s ≤ a ^ 2 →
  𝒢.w262278 (w442725 a β) X L (depth a β * L) J →
    𝒢.w131981 (w442725 a β) X (L + w353121 (w442725 a β) 1) 6 ∧ 𝒢.w131981 (w442725 a β) X (L + w353121 (w442725 a β) 1) 2

def w767359 : Prop := w882967 → w643908 → w311652 → w716025 → w792970 → w527279 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.v938478 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K), 2 ≤ X →
  𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → 𝒢.w131981 (w442725 a β) X (L + w353121 (w442725 a β) 1) 6 →
  (∀ k, 𝒢.T k ∈ Set.range c) → (∀ k, 𝒢.w799124 X L (c k)) → Function.Surjective ε.e →
  𝒢'.v502187 (w252182 a β) X (L + w353121 (w442725 a β) 1) ξ →
  w779523 (w252182 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ), let f := fun l => aeval (ε.j ∘ c) (τ l)
      (∀ l, v992012 (w314825 0 (w252182 a β)) (τ l)) ∧
      𝒢'.v502187 (2 * w314825 0 (w252182 a β)) X (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 1) f ∧
      LinearIndependent F (𝒢'.w581994 (𝒢'.D ∘ ε.e) f).row ∧
      𝒢'.v113175 (w442725 a β) (X ^ size (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 6)) ξ f
        (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def w453498 : Prop := w311652 → w206330 → w085139 → w928414 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L N : ℕ) (J : ℝ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.v938478 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ),
  w731405 → 1 ≤ J → 𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → w442725 a β ≤ L →
  𝒢.w131981 (w442725 a β) X (L + w353121 (w442725 a β) 1) 2 →
  (∀ k, 𝒢.w799124 X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) →
  (∀ l, v992012 (w314825 0 (w252182 a β)) (τ l)) →
  𝒢'.v502187 (2 * w314825 0 (w252182 a β)) X (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 1)
    (fun l => aeval (ε.j ∘ c) (τ l)) →
  LinearIndependent F (𝒢'.w581994 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l))).row →
    let f₀ := fun l => aeval c (τ l)
    𝒢.v752461 (w442725 a β) X (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 1) J f₀ ∧
    LinearIndependent ℚ (𝒢.w581994 𝒢.D f₀).row ∧
    (∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F)) ∧
    𝒢'.w581994 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.w581994 𝒢.D f₀).map Rat.cast

def w233527 : Prop := w311652 → w237312 → ∀ (𝒢 : Germ ℚ) (a β X L N : ℕ) (J : ℝ)
  (f₀ : Fin N → 𝒢.K), 1 ≤ a → 𝒢.s ≤ a ^ 2 → 𝒢.w262278 (w442725 a β) X L (depth a β * L) J →
  𝒢.v752461 (w442725 a β) X (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 1) J f₀ →
  LinearIndependent ℚ (𝒢.w581994 𝒢.D f₀).row →
    w654520 (𝒢.z.val ∘ f₀) (𝒢.w581994 𝒢.D f₀) (Real.exp (J / (2 ^ (β + 2) * a ^ 2)))

def w939605 : Prop := w394013 → ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι : Type) (m N n M : ℕ)
  (Λ : ℝ) (ξ : ι → 𝒢.K) (f : Fin N → 𝒢.K) (u : Fin m → Derivation ℚ 𝒢.K 𝒢.K) (y : Fin N → ℚ)
  (U : Matrix (Fin m) (Fin N) ℚ) (e₀ : Matrix (Fin m) (Fin m) ℚ), 2 ≤ M →
  𝒢.v113175 n M ξ f (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢.K 𝒢.K) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.w581994 u f = U.map Rat.cast → (∀ w i, w403795 w (Real.exp Λ) y ((e₀ * U) i)) →
    ∀ (s : ℕ) (I : Fin s → Fin m), ∃ N' : ℕ, 0 < N' ∧ Real.log N' ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      w176860 N' (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) ((e₀.submatrix I id).map Rat.cast * 𝒢.w581994 u ξ)

def v299431 : Prop := ∀ (F : Type) [Field F] [CharZero F] (m n : ℕ) (ι : Type) (g : Fin m → Fin n)
  (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ), Function.Bijective g → e₀.det ≠ 0 →
    ∃ e : Matrix (Fin n) (Fin n) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin n), ∃ I₀ : Fin s → Fin m,
      e.submatrix I id * Z = (e₀.submatrix I₀ id).map Rat.cast * Z.submatrix g id

def w976010 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (ι : Type) (N : ℕ) (Λ Λ' : ℝ) (x : ι → F)
  (Z : Matrix (Fin s) ι F), Λ ≤ Λ' → w176860 N Λ x Z → w176860 N Λ' x Z

def w819753 : Prop := w967228 → ∀ (a β X L m d : ℕ) (J : ℝ), 1 ≤ a → d ≤ a → 2 ≤ X → w442725 a β ≤ L →
  ((m + 2) ^ size (depth a β * L) : ℕ) * Real.log X ≤ J →
    let M : ℕ := X ^ size (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 6)
    1 ≤ J ∧ 4 * (w442725 a β : ℝ) ^ 2 * (d + 2) * Real.log M ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
      J / (2 ^ (β + 2) * a ^ 2) + Real.log M + 1 ≤ J / (2 ^ (β + 1) * a ^ 2)

end w439130.V.w121505.w416015.w139989
