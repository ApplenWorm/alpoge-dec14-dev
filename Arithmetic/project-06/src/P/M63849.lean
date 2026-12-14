import P.M28426

noncomputable section
namespace w439130.w660845
open Polynomial D

section
variable {K : Type} [Field K]
structure w049288 (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  w289551 : w654877 a (a * N) G
  w403806 : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  ne : Δ ≠ 0
  w305798 : Δ.natDegree ≤ a * N * (N - 1)
  w821038 : w654877 a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  w127315 : w654877 a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  w130284 : v409239 c = v409239 G ^ p * w504903 p - G ^ (p - 1) * v409239 G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * v409239 G)) →
    h.natDegree + N < Δ.natDegree

def v407895 (p N : ℕ) : ℕ := p + (p + 2 * N - 1) / (2 * N)
def w943200 (p a N : ℕ) (Δ : K[X]) (k : ℤ) (R R' : K[X][X]) : Prop :=
  w654877 a ((p * Δ.natDegree : ℕ) - k) R ∧ w654877 a ((p * Δ.natDegree : ℕ) - k - v407895 p N) R'
end

def w456038 (p N : ℕ) : ℕ := (p + 8 * N - 1) / (8 * N)
def w601201 (p a N : ℕ) : ℕ := p * (a * N * (N - 1) + a + 2)

def w556601 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X])
  (Δ : K[X]), w049288 p a N G b c Δ →
  (∀ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' →
    v208099 p G b c Δ (v597811 G q - derivative G * w504903 p * w020806 + v409239 G * X ^ (p - 1) * qs) (v597811 G qs) (v597811 G w020806)
      (v597811 G R - derivative G * w504903 p * R') (v597811 G R')) ∧
  (∀ w q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' → v208099 p G b c Δ (w * q) (w * qs) (w * w020806) (w * R) (w * R')) ∧
  (∀ q qs w020806 R R' q₂ w745234 w552711 R₂ R₂' : K[X][X], v208099 p G b c Δ q qs w020806 R R' → v208099 p G b c Δ q₂ w745234 w552711 R₂ R₂' →
    v208099 p G b c Δ (q + q₂) (qs + w745234) (w020806 + w552711) (R + R₂) (R' + R₂')) ∧
  v208099 p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def w792882 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * v597811 G R - R * v597811 G R' - derivative G * w504903 p * R' ^ 2

def w003172 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 30 * a * N ^ 2 < p →
  p * (N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (v409239 G ^ p)))))

def w075576 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∃ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' ∧ w943200 p a N Δ ((w456038 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'
def w744419 : Prop := w003172 → w075576

def w093960 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, w672347 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' ∧ w943200 p a N Δ (w456038 p N : ℤ) R R' ∧
      w672347 R t0 s0 + w672347 R' t0 s0 * t1 ≠ 0
def w986660 : Prop := w075576 → w556601 → w792882 → w093960

def w172429 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' → w943200 p a N Δ 0 R R' →
    ∃ q' w939531 w558500 : K[X][X], v208099 p G b c Δ q' w939531 w558500 R R' ∧ w654877 a (w601201 p a N : ℕ) q' ∧
      w654877 a ((p * Δ.natDegree + a * (N - 1) : ℕ) : ℤ) w939531 ∧ w654877 a ((w601201 p a N : ℤ) - 2 * p) w558500

end w439130.w660845
