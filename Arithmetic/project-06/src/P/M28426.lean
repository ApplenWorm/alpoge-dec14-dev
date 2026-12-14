import P.M67629

noncomputable section
namespace w439130.D
open Polynomial

def w672347 {K : Type} [Field K] (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

def w601201 (p a N : ℕ) : ℕ := p * (a * N + 2)

def w999544 : Prop := ∀ (K : Type) [Field K] (a N n : ℕ) (G u : K[X][X]) (hG : G.Monic), G.natDegree = N →
  w654877 a (a * N : ℕ) G → w654877 a (n : ℕ) u → ∀ i ≤ N,
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff (N - i)).natDegree ≤ i * n

def w003172 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (v409239 G ^ p)))))

def w075576 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∃ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' ∧ w943200 p a N ((w456038 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'

def w093960 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, w672347 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' ∧ w943200 p a N (w456038 p N : ℤ) R R' ∧
      w672347 R t0 s0 + w672347 R' t0 s0 * t1 ≠ 0

def w172429 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' → w943200 p a N 0 R R' →
    ∃ q' w939531 w558500 : K[X][X], v208099 p G b c Δ q' w939531 w558500 R R' ∧ w654877 a (w601201 p a N : ℕ) q' ∧
      w654877 a ((w601201 p a N : ℤ) - (a + 1) * p) w939531 ∧ w654877 a ((w601201 p a N : ℤ) - 2 * p) w558500

end w439130.D
