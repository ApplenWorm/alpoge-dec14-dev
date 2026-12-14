module
public import P.M41403

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def w735239 {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : w632181 R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ w358701 : MvPolynomial (w650207 s m) R, (∀ a, w358701.coeff a ∈ V) ∧ w821299 (w112940 p) κ w358701 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (w617962 p u u' t) w358701

def w735338 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : w632181 R s m),
  (∀ b, q.coeff b ∈ V) → w821299 (w944057 p) W q → w735239 p K V (2 * W) q 0 0 0

def w442344 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : w632181 R s m),
  (∀ b, q.coeff b ∈ V) → w821299 (w944057 p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    w821299 (w125640 p i₀) N (w537215 p R m e i₀ q) → w735239 p K V (4 * W) q e 0 (min N W)

def w752820 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : w632181 R s m),
  (∀ b, q.coeff b ∈ V) → w821299 (w944057 p) W q → ∀ e : Fin s → ℤ, w735239 p K V (2 * W) q e 1 W

def v704209 : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def w877294 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), w821299 d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def w270025 : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : w943908 K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def w169707 : Prop := w286904 p K → w735338 p K → w442344 p K → w752820 p K →
  w270025 K → w865998 p K

def w516008 : Prop := w877294 → w735338 p K

def w729504 : Prop := v704209 p → w877294 → w442344 p K

def w016976 : Prop := v704209 p → w877294 → w752820 p K

end w439130.w966260.w738162
