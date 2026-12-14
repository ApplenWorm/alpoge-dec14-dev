module
public import P.M84184
public import P.M56443

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial NumberField w357961.w560388.w846893 w439130.w966260.Core

structure w263970 (B : Type) [CommRing B] (η ζ : Type) where
  D : B
  vp : B
  β : B
  W : B[X]
  be : B[X]
  e : B[X]
  y : η → B[X]
  w456816 : ζ → B[X]
  w646542 : ζ → B[X]
  w476996 : ζ → B[X]
  θ : ζ → B[X]
  e' : ζ → B[X]

structure w263970.w565168 {B η ζ : Type} [CommRing B] (𝒞 : w263970 B η ζ) {R : Type} [CommRing R] (χ : B →+* R) (A : Type)
    (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] where
  Θ : A → R
  ρ : ∀ i, E i → R
  s : ∀ i, A → E i
  inj : Function.Injective Θ ∧ ∀ i, Function.Injective (ρ i)
  w883369 : 𝒞.W.map χ = ∏ a, (X - C (Θ a)) ∧ ∀ i, (𝒞.w646542 i).map χ = ∏ σ, (X - C (ρ i σ))
  w456816 : ∀ i a, (𝒞.w456816 i).eval₂ χ (Θ a) = ρ i (s i a)

section
variable {B η ζ R A : Type} {E : ζ → Type} [CommRing B] [CommRing R] [Fintype A] [∀ i, Fintype (E i)]
  {𝒞 : w263970 B η ζ} {χ : B →+* R} (S : 𝒞.w565168 χ A E)

def w263970.w565168.w077896 (T : w189047 R η ζ A E) : Prop :=
  T.s = S.s ∧ T.vp = χ 𝒞.vp ∧ T.β = χ 𝒞.β ∧
    (∀ i σ, T.w456816 i σ = (𝒞.θ i).eval₂ χ (S.ρ i σ) ∧ T.ep' i σ = (𝒞.e' i).eval₂ χ (S.ρ i σ) ∧
      χ 𝒞.D * T.z i σ = (𝒞.w476996 i).eval₂ χ (S.ρ i σ)) ∧
    ∀ a, T.f670928 a = 𝒞.e.eval₂ χ (S.Θ a) ∧ χ 𝒞.D * T.be a = 𝒞.be.eval₂ χ (S.Θ a) ∧
      ∀ j, χ 𝒞.D * T.y j a = (𝒞.y j).eval₂ χ (S.Θ a)

def w263970.w565168.v893965 (k₂ : ℕ) : Prop :=
  χ 𝒞.D ≠ 0 ∧ χ 𝒞.vp ≠ 0 ∧ χ 𝒞.β ≠ 0 ∧ (∀ i, Function.Injective fun σ => (𝒞.θ i).eval₂ χ (S.ρ i σ)) ∧
    (∀ i σ, (𝒞.e' i).eval₂ χ (S.ρ i σ) ≠ 0) ∧ ∑ a, 𝒞.e.eval₂ χ (S.Θ a) ^ k₂ ≠ 0
end

def w117238 {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : w263970 B η ζ) (k₁ k₂ : ℕ) {M : ℕ} (D' : B) (N : ℕ)
    (b : Fin M → B) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R),
    (IsUnit (χ D') → IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.w646542 i).map χ).Separable) ∧
    ∀ (A : Type) (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E),
      (S.v893965 k₂ → χ D' ≠ 0) ∧
      (IsUnit (χ D') → ∃ (T : w189047 R η ζ A E) (r : Fin M → R), S.w077896 T ∧ T.v364617 k₁ k₂ ∧
        (∀ a, χ D' ^ N * r a = χ (b a)) ∧ Set.range r = T.w382262)

def v692232 : Prop :=
  ∀ (B η ζ : Type) [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : w263970 B η ζ) (k₁ k₂ : ℕ), 𝒞.W.Monic → (∀ i, (𝒞.w646542 i).Monic) →
    ∃ (D' : B) (M N : ℕ) (b : Fin M → B), w117238 𝒞 k₁ k₂ D' N b

def w263970.v169393 {B η ζ : Type} [CommRing B] (𝒞 : w263970 B η ζ) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) : w263970 B η ζ :=
  { 𝒞 with θ := θ, e' := e', e := e, vp := vp, β := β }

def w263970.w565168.v169393 {B η ζ : Type} [CommRing B] {𝒞 : w263970 B η ζ} {R : Type} [CommRing R] {χ : B →+* R} {A : Type}
    {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) :
    (𝒞.v169393 θ e' e vp β).w565168 χ A E :=
  { Θ := S.Θ, ρ := S.ρ, s := S.s, inj := S.inj, w883369 := S.w883369, w456816 := S.w456816 }

def v721114 {ζ : Type} (δ : ℕ) (h : ℝ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Prop :=
  (∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ ∧ ∀ k, Height.logHeight₁ (a.coeff k) ≤ h) ∧
    Height.logHeight₁ vp ≤ h ∧ Height.logHeight₁ β ≤ h

def w046811 (δ : ℕ) (w598983 : Bool) : ℕ := if w598983 then δ * (δ + 1) ^ 4 else 0

def w604999 : Prop :=
  ∀ δ k₁ k₂ : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : w263970 ℚ η ζ)
    (S : 𝒞.w565168 (algebraMap ℚ L) A E) (a₀ : A) (w598983 : Bool) (Ps : Finset ℕ) (w : ℕ → w682678 L) (w413114 : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ v992012 S.Θ (w q) q (w413114 q) ∧ (∀ i, v992012 (S.ρ i) (w q) q (w413114 q)) ∧
      (∀ a, w961495 (w q) q (-w413114 q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, w961495 (w q) q (-w413114 q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, w961495 (w q) q (-w413114 q) (v (𝒞.w476996 i) (S.ρ i σ))) ∧
      (∀ j, w961495 (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, w961495 (w q) q 0 (v (𝒞.w476996 i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ w413114 q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (w598983 = false → δ < q ∧ ∀ i, w581013 (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, v721114 δ (cN * (1 + ∑ q ∈ Ps, (w413114 q + 1) * Real.log q)) θ e' e vp β ∧
      (S.v169393 θ e' e vp β).v893965 k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.v169393 θ e' e vp β).w077896 T → T.v364617 k₁ k₂ → ∀ t ∈ T.w382262, w961495 (w q) q 0 t) ∧
        w628036 (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - w046811 δ w598983 * (k₁ + 1) ≤ padicValRat q β

def w175584 : Prop :=
  ∀ δ k₁ k₂ c : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : w263970 ℚ η ζ)
    (S : 𝒞.w565168 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.w476996 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.w476996 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, v721114 δ (cN * (B + 1)) θ e' e vp β ∧ (S.v169393 θ e' e vp β).v893965 k₂ ∧
      (∀ T, (S.v169393 θ e' e vp β).w077896 T → T.v364617 k₁ k₂ → ∀ t ∈ T.w382262, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

def w423634 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k : ℕ), m.Monic → ∃ e : ℕ,
    ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, v023688 (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      w634623 c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * w634623 c (fun l => (t l : L)) x a) ∧
        house (V * w634623 c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def w177309 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (δ : ℕ) (x : L) (H : ℝ), Module.finrank ℚ L ≤ δ → IsIntegral ℤ x → x ≠ 0 →
    0 ≤ H → house x ≤ Real.exp H →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ IsIntegral ℤ (N / x) ∧ ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ x‖

def w910322 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) (q V : ℕ) (x : L), Over w q → 0 < V →
    IsIntegral ℤ ((V : L) * x) → w961495 w q (-(padicValNat q V : ℤ)) x

def w212787 : Prop :=
  ∀ (V : ℕ) (Ps : Finset ℕ), 0 < V → (∀ q ∈ Ps, q.Prime) → ∑ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q ≤ Real.log V

def w632584 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ), ∃ k, ∀ Q, ∃ J₀ Q' : ℕ, ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J →
    (∀ g, Q' * v023688 (c g) ≤ J) → v665907 k Q J (w294026 c MvPolynomial.X F)

end w439130.w966260.Loc
