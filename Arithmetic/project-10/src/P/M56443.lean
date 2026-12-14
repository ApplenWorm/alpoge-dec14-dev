module
public import P.M98485
public import P.M44174

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial w357961.w560388.w846893 w439130.w966260.Core

def w578878 : Prop :=
  ∀ (B : Type) [CommRing B] (m a : B[X]), m.Monic → ∃ (t : B) (g : B[X]), g.natDegree ≤ m.natDegree ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R) (ι : Type) [Fintype ι] (ρ : ι → R),
      Function.Injective ρ → m.map χ = ∏ i, (X - C (ρ i)) →
      χ t = ∑ i, a.eval₂ χ (ρ i) ∧ g.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i)))) ∧
    ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ (g.coeff 0)) → IsCoprime (m.map χ) (a.map χ)

structure w189047 (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  w456816 : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  f670928 : A → R
  be : A → R
  w705934 : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  w733006 : R

namespace w189047
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : w189047 R η ζ A E)

def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.w456816 i σ - T.w456816 i σ')

def w891608 (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.w456816 i σ'))

def w580876 : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.f670928 a *
  j.elim ![1, T.vp, T.w705934 a] (Sum.elim (T.y · a) fun v => ![T.w456816 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def v364617 (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.w705934 a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.w733006 * ∑ a, T.f670928 a ^ k₂ = T.vp

def w382262 : Set R :=
  {t | t = T.w733006 ∨
    (∃ i k, t = (∏ σ, (X - C (T.w456816 i σ))).coeff k ∨ t = (T.w891608 i (T.ep' i)).coeff k ∨
      t = (T.w891608 i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.w580876 j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.w580876 j a ^ μ j}
end w189047

def v073901 : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) (i : ι),
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).eval (θ i) =
      a i * ∏ σ' ∈ Finset.univ.erase i, (θ i - θ σ')

def w124581 : Prop :=
  ∀ (K S : Type) [Field K] [CommRing S] [Algebra K S] (w439279 : ℕ → Submodule K S) (η ι : Type) [Fintype η] [Fintype ι]
    (y : η → ι → S), Monotone w439279 → (1 : S) ∈ w439279 0 → (∀ a b, w439279 a * w439279 b ≤ w439279 (a + b)) →
    (∀ a k, (∏ i, (X - C (y a i))).coeff k ∈ w439279 1) →
    (∀ μ : η → ℕ, (∀ a, μ a < Fintype.card ι) → ∑ i, ∏ a, y a i ^ μ a ∈ w439279 1) →
    ∀ (b : S) (k : ℕ) (μ : η → ℕ), b ∈ w439279 k → ∑ i, b * ∏ a, y a i ^ μ a ∈ w439279 (k + ∑ a, μ a + 1)

def w475049 (c w568087 k : ℕ) : ℕ := 2 * c * (k + w568087) + 1

def w232133 : Prop :=
  ∀ δ n : ℕ, ∃ w929975 : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (w568087 k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : w189047 (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : v129527 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.v364617 (w929975 * w568087) (w475049 w929975 w568087 k) → T.vp.coeff 0 ≠ 0 →
    T.w382262 ⊆ Set.range r → R ∈ w271546 p _ K 1 k → R ∈ w271546 p _ K (Sum.elim 0 1) w568087 →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ w439130.V.v748001.w714333 p K n r (2 * w475049 w929975 w568087 k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

def w802876 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : v129527 (w357961.w080701.w702044 p) fun _ : σ => n) (R : v129527 (w357961.w080701.w702044 p) fun _ : ζ => n) (Ω : Type) [Field Ω]
    [Algebra (w357961.w080701.w702044 p) Ω] (j : v129527 (w357961.w080701.w702044 p) (fun _ : σ ⊕ ν => n) →ₐ[w357961.w080701.w702044 p] Ω)
    (y : w300491 p ζ Ω), 0 < n → Function.Injective j →
    (MvPolynomial.aeval (w300491.map j.toRingHom (w317477 p _ _)) D).coeff 0 = 0 ∨
      ((∀ w, MvPolynomial.aeval (w300491.map j.toRingHom (w317477 p _ _)) D * y w =
          MvPolynomial.aeval (w300491.map j.toRingHom (w317477 p _ _)) (b w)) ∧
        ev _ _ (fun l => w300491.map j.toRingHom (w317477 p (fun _ : σ ⊕ ν => n) (w357961.w080701.w702044 p)) (.inl l)) Q₀ =
          (w300491.map j.toRingHom (w317477 p (fun _ : σ ⊕ ν => n) (w357961.w080701.w702044 p)) (.inr i)).coeff 0 ^ p ^ (n - 1) *
            ev _ _ y R) →
    w049283 p n D b i Q₀ R

end w439130.w966260.Loc
