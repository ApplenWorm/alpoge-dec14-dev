module
public import P.M48354

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace w439130.w250134

structure w390194 (κ : Type) (R : Type) [CommRing R] where
  G : R[X][Y]
  π : R[X]
  b : R
  ρ : R
  w609053 : R
  D : R[X]
  num : κ → R[X][Y]
  wt : κ → ℕ

structure w130153 (κ : Type) (N : ℕ) (R : Type) [CommRing R] where
  χ : κ → R[X][Y]
  τ : (κ → Fin N) → R[X]

variable {κ : Type} {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace w390194

variable (L : w390194 κ R)

def w560990 (f : R →+* S) : w390194 κ S where
  G := L.G.map (mapRingHom f)
  π := L.π.map f
  b := f L.b
  ρ := f L.ρ
  w609053 := f L.w609053
  D := L.D.map f
  num c := (L.num c).map (mapRingHom f)
  wt := L.wt

def w393044 : R[X] := C L.w609053 * (L.π - C L.b)

def v724479 {K : Type} [Field K] [Algebra R K] (x : K) : K := aeval x L.w393044

def v080867 {K : Type} [Field K] [Algebra R K] (x y : K) (c : κ) : K :=
  aevalAeval x y (L.num c) / aeval (L.v724479 x) L.D ^ L.wt c

structure w169095 (n m : ℕ) : Prop where
  w116226 : w829881 n L.G
  w209693 : w829881 m L.π
  unit : L.ρ * L.w609053 = 1

end w390194

namespace w130153

variable (t : w130153 κ N R)

def w560990 (f : R →+* S) : w130153 κ N S where
  χ c := (t.χ c).map (mapRingHom f)
  τ γ := (t.τ γ).map f

def v716576 : Set R := (⋃ c, w344380 (t.χ c)) ∪ ⋃ γ, w270035 (t.τ γ)

structure w009652 [Fintype κ] (L : w390194 κ R) (n m : ℕ) : Prop where
  monic : ∀ c, w829881 (n * m) (t.χ c)
  eqn : ∀ c, L.G ∣ ∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.w393044) * L.num c ^ j *
    C (L.D.comp L.w393044) ^ (L.wt c * (n * m - j))
  trace : ∀ γ, t.τ γ * L.D ^ (∑ c, L.wt c * γ c) =
    (w109326 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)

structure w165908 [Fintype κ] {k K : Type} [Field k] [Field K] [Algebra k K] (t : w130153 κ N k) (T : K)
    (u : κ → K) : Prop where
  eqn : ∀ c, aevalAeval T (u c) (t.χ c) = 0
  trace : ∀ γ : κ → Fin N, Algebra.trace k⟮T⟯ K (∏ c, u c ^ (γ c : ℕ)) = aeval (AdjoinSimple.gen k T) (t.τ γ)

end w130153

end w439130.w250134
