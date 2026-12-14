module
public import P.M20894

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial NumberField w357961 w357961.w560388.w846893 w439130.w966260.Core

abbrev w249891 (ζ : Type) (δ : ℕ) : Type := (ζ × Fin 2 × Fin δ) ⊕ Fin δ ⊕ Fin 2

abbrev w373012 (ν ζ φ : Type) (δ : ℕ) : Type := ν ⊕ Unit ⊕ Option φ × w249891 ζ δ

def w238639 {σ ν ζ φ : Type} {δ : ℕ} (f : Option φ) (v : w249891 ζ δ) : σ ⊕ w373012 ν ζ φ δ := .inr (.inr (.inr (f, v)))

def w570199 {σ ν ζ φ : Type} {δ : ℕ} : σ ⊕ ν → σ ⊕ w373012 ν ζ φ δ := Sum.map id .inl

def w575919 {γ σ ν η ζ φ : Type} (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (δ : ℕ) (f : Option φ) :
    w263970 (MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) η ζ :=
  let up := (MvPolynomial.rename (R := ℤ) (Sum.map id (w570199 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  let g := f.getD 𝒜.inf
  let V := fun v => MvPolynomial.X (R := ℤ) (Sum.inr (w238639 (σ := σ) (ν := ν) f v) : γ ⊕ _)
  { D := up 𝒜.D, W := 𝒜.W.map up, be := (𝒜.be g).map up, y := fun j => (𝒜.y g j).map up,
    w456816 := fun i => (𝒜.w456816 g i).map up, w646542 := fun i => (𝒜.w646542 g i).map up, w476996 := fun i => (𝒜.w476996 g i).map up,
    vp := V (.inr (.inr 0)), β := V (.inr (.inr 1)), e := ∑ k : Fin δ, C (V (.inr (.inl k))) * X ^ (k : ℕ),
    θ := fun i => ∑ k : Fin δ, C (V (.inl (i, 0, k))) * X ^ (k : ℕ),
    e' := fun i => ∑ k : Fin δ, C (V (.inl (i, 1, k))) * X ^ (k : ℕ) }

def w149447 {γ σ ν η ζ φ : Type} (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (g : φ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) : w263970 ℚ η ζ :=
  { D := w294026 c t 𝒜.D, W := 𝒜.W.map (w294026 c t), be := (𝒜.be g).map (w294026 c t), y := fun j => (𝒜.y g j).map (w294026 c t),
    w456816 := fun i => (𝒜.w456816 g i).map (w294026 c t), w646542 := fun i => (𝒜.w646542 g i).map (w294026 c t),
    w476996 := fun i => (𝒜.w476996 g i).map (w294026 c t), vp := 1, β := 1, e := 1, θ := fun _ => 1, e' := fun _ => 1 }

structure w206157 {γ σ ν η ζ φ : Type} (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  deg : 𝒜.W.natDegree ≤ δ ∧ ∀ f i, (𝒜.w646542 f i).natDegree ≤ δ
  size : 1 ≤ J ∧ (∀ g, v023688 (c g) ≤ J) ∧ ∀ l, Height.logHeight₁ (t l) ≤ k * J
  w765667 : 𝒜.w165908 c ∧ w294026 c t 𝒜.D ≠ 0 ∧ ∀ f i, ((𝒜.w646542 f i).map (w294026 c t)).Separable
  field : Nat.card (L ≃ₐ[ℚ] L) ≤ δ ∧ (𝒜.W.map (w294026 c (w851393.v749107 t L))).Splits ∧
    (∀ f i, ((𝒜.w646542 f i).map (w294026 c (w851393.v749107 t L))).Splits) ∧ w634623 c (w851393.v749107 t L) ϑ 𝒜.W = 0
  ne : ∀ f, 𝒜.v996149 c t ϑ f ≠ 0

def w991617 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ)
    (g : φ), ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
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

def w784305 : Prop :=
  ∀ δ n : ℕ, ∃ w929975 : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (w568087 k M N : ℕ)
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

def w882863 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ),
    0 < k₂ → w117238 (w575919 𝒜 δ (some g)) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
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

def w983377 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ),
    0 < k₂ → w117238 (w575919 𝒜 δ none) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      w206157 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.w491099 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.w011396 c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : w249891 ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ w373012 ν ζ φ δ → ℚ, t' ∘ w570199 = t → (∀ v, t' (w238639 none v) = Y v) →
          w294026 c t' D' ≠ 0 ∧ ∀ a, |((w294026 c t' (b a) / w294026 c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

end w439130.w966260.Loc
