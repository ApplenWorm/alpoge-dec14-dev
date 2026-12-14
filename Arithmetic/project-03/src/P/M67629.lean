import P.M55809

noncomputable section
namespace w439130.D
open Polynomial

section
variable {K : Type} [Field K]
def w654877 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def v409239 (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def v597811 (G u : K[X][X]) : K[X][X] := derivative G * v409239 u - v409239 G * derivative u
abbrev w504903 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure w049288 (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  w289551 : w654877 a (a * N) G
  w403806 : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  w305798 : Δ.natDegree = a * N * (N - 1)
  w821038 : w654877 a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  w127315 : w654877 a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  w130284 : v409239 c = v409239 G ^ p * w504903 p - G ^ (p - 1) * v409239 G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * v409239 G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def v208099 (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs w020806 R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * w020806 - b ^ p * v409239 G ^ p * qs - R'

def w943200 (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  w654877 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ w654877 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def w456038 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def w399559 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), w654877 a n u → w654877 a m v → w654877 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), w654877 a n u → w654877 a n v → w654877 a n (u + v) ∧ w654877 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → w654877 a n u → w654877 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), w654877 a n u → w654877 a (n - 1) (v409239 u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), w654877 a n u → w654877 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → w654877 a (a * N) G → w654877 a n u →
    w654877 a n (u %ₘ G) ∧ w654877 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (w654877 a (n + h.natDegree) (C h * u) ↔ w654877 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), w654877 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def w556601 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  w049288 p a N G b c Δ →
  (∀ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' →
    v208099 p G b c Δ (v597811 G q - derivative G * w504903 p * w020806 + v409239 G * X ^ (p - 1) * qs) (v597811 G qs) (v597811 G w020806)
      (v597811 G R - derivative G * w504903 p * R') (v597811 G R')) ∧
  (∀ w q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' → v208099 p G b c Δ (w * q) (w * qs) (w * w020806) (w * R) (w * R')) ∧
  (∀ q qs w020806 R R' q₂ w745234 w552711 R₂ R₂' : K[X][X], v208099 p G b c Δ q qs w020806 R R' → v208099 p G b c Δ q₂ w745234 w552711 R₂ R₂' →
    v208099 p G b c Δ (q + q₂) (qs + w745234) (w020806 + w552711) (R + R₂) (R' + R₂')) ∧
  v208099 p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def w792882 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * v597811 G R - R * v597811 G R' - derivative G * w504903 p * R' ^ 2

def w958597 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → w654877 a (a * N : ℕ) G → w654877 a (a * G₁.natDegree : ℕ) G₁ ∧ w654877 a (a * G₂.natDegree : ℕ) G₂

end w439130.D
