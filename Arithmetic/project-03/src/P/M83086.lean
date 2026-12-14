module
public import P.M10469
public import P.M62184

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial NumberField w357961 w357961.w560388.w846893 w439130.w966260.Core

def w227868 (δ n w929975 : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (w568087 k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w080701.w702044 p) Ω]
    (x : w300491 p (σ ⊕ w373012 ν ζ φ δ) Ω) (r : w300491 p (Fin M) Ω) (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n)
    (R : v129527 (w080701.w702044 p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.w646542 (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    w117238 (w575919 𝒜 δ f) (w929975 * w568087) (w475049 w929975 w568087 k) D' N b → 𝒜.w165908 c →
    R ∈ w271546 p _ _ 1 k → R ∈ w271546 p _ _ (Sum.elim 0 1) w568087 → 𝒜.w042895 c p n (f.getD 𝒜.inf) Q₀ R →
    (w294026 c x D').coeff 0 ≠ 0 → (∀ a, w294026 c x D' ^ N * r a = w294026 c x (b a)) →
    ∃ R' ∈ w271546 p (fun _ : Fin M => n) (w080701.w702044 p) 1 (2 * w475049 w929975 w568087 k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (w238639 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def w724314 {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    w206157 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (w149447 𝒜 g c t).w565168 (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : w682678 L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((w149447 𝒜 g c t).D : L)
        v992012 S.Θ w q (padicValNat q V) ∧ (∀ i, v992012 (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, w961495 w q (-(padicValNat q V : ℤ)) (v (w149447 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, w961495 w q (-(padicValNat q V : ℤ)) (v ((w149447 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, w961495 w q (-(padicValNat q V : ℤ)) (v ((w149447 𝒜 g c t).w476996 i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (w149447 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((w149447 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (w149447 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((w149447 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((w149447 𝒜 g c t).w476996 i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (w149447 𝒜 g c t).be (S.Θ a₀)

def w331637 {γ σ ν η ζ φ : Type} (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → w682678 L),
      w206157 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.w491099 c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.w011396 c t ϑ g i) ≤ 1) ∧
        (𝒜.w598983 g = false → δ < (q : ℕ) ∧ ∀ i, w581013 (w q) (𝒜.w139685 c t ϑ g i))) →
      ∃ Y : w249891 ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, w628036 (w q) q (𝒜.v996149 c t ϑ g) - 1 - w046811 δ (𝒜.w598983 g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ w373012 ν ζ φ δ → ℚ, t' ∘ w570199 = t → (∀ v, t' (w238639 (some g) v) = Y v) →
          w294026 c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (w294026 c t' (b a) / w294026 c t' D' ^ N)

def w389610 {γ σ ν η ζ φ : Type} (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      w206157 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.w491099 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.w011396 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : w249891 ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ w373012 ν ζ φ δ → ℚ, t' ∘ w570199 = t → (∀ v, t' (w238639 none v) = Y v) →
          w294026 c t' D' ≠ 0 ∧ ∀ a, |((w294026 c t' (b a) / w294026 c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def w768956 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), v534810.w381917 G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → w724314 𝒜 δ k g (e G)

def w023548 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ), v534810.w381917 G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → w117238 (w575919 𝒜 δ (some g)) k₁ k₂ D' N b → w331637 𝒜 δ k k₁ N g D' b (e G)

def w969866 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ), v534810.w381917 G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → w117238 (w575919 𝒜 δ none) k₁ k₂ D' N b → w389610 𝒜 δ k N D' b (e G)

def w263970.v992012 {ι η ζ : Type} (𝒞 : w263970 (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (v534810.v992012 G 𝒞.D ∧ v534810.v992012 G 𝒞.vp ∧ v534810.v992012 G 𝒞.β) ∧
    (v534810.w596923 G 𝒞.W ∧ v534810.w596923 G 𝒞.be ∧ v534810.w596923 G 𝒞.e) ∧ (∀ j, v534810.w596923 G (𝒞.y j)) ∧
    ∀ i, v534810.w596923 G (𝒞.w456816 i) ∧ v534810.w596923 G (𝒞.w646542 i) ∧ v534810.w596923 G (𝒞.w476996 i) ∧
      v534810.w596923 G (𝒞.θ i) ∧ v534810.w596923 G (𝒞.e' i)

def w616844 (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : w263970 (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.w646542 i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.v992012 G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), w117238 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      v534810.v992012 (ce G) D' ∧ ∀ a, v534810.v992012 (ce G) (b a)

end w439130.w966260.Loc
