import P.M58935

noncomputable section
namespace w403962.w897473
open Polynomial

section
variable {K : Type} [Field K]

def w476273 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

def w950630 (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)

def w780761 (G u : K[X][X]) : K[X][X] := derivative G * w950630 u - w950630 G * derivative u

abbrev w556010 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure w193718 (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  w344710 : w476273 a (a * N) G
  irreducible : Irreducible G
  w814102 : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  w060258 : Δ.natDegree = a * N * (N - 1)
  w303937 : w476273 a (a * (N - 1) * (N - 1)) b
  w577594 : G ∣ C Δ - b * derivative G
  w480603 : w476273 a (p * a * N) c
  w023261 : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  w323688 : w950630 c = w950630 G ^ p * w556010 p - G ^ (p - 1) * w950630 G
  w852237 : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * w950630 G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def w660772 (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs w020806 R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * w020806 - b ^ p * w950630 G ^ p * qs - R'

def w532386 (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  w476273 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    w476273 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

def w640416 (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end

def w845526 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def w218196 (p a N : ℕ) : ℕ := p * (a * N + 2)

def w399559 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), w476273 a n u → w476273 a m v → w476273 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), w476273 a n u → w476273 a n v →
    w476273 a n (u + v) ∧ w476273 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → w476273 a n u → w476273 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), w476273 a n u → w476273 a (n - 1) (w950630 u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), w476273 a n u → w476273 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → w476273 a (a * N) G →
    w476273 a n u → w476273 a n (u %ₘ G) ∧ w476273 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (w476273 a (n + h.natDegree) (C h * u) ↔ w476273 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), w476273 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def w958597 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
  G₁.Monic → G₂.Monic → G.natDegree = N → w476273 a (a * N : ℕ) G →
  w476273 a (a * G₁.natDegree : ℕ) G₁ ∧ w476273 a (a * G₂.natDegree : ℕ) G₂

def w003172 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]), w193718 p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (w950630 G ^ p)))))

end w403962.w897473
