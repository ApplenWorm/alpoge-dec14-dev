import P.M79584
import P.M65069
import P.M47438

noncomputable section
namespace w439130.w660845
open Polynomial w357961.w560388.w846893
open D (w101995 w991243 w330585 w519127 w654877 v208099 w672347 w184290 w933866 w074208 w647319 w267009)

def w831172 (a N : ℕ) : Fin 3 → ℕ := ![2 * N, 2 * N * a, 1]
def w499190 (ω : Fin 3 → ℕ) (p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * ω v.1

section
variable {K : Type} [Field K]
def hom (a N e : ℕ) (u : K[X][X]) : w101995 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : w101995 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
    MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i))
def w781207 (C0 : MvPolynomial (Fin 3) K) : K[X][X] := MvPolynomial.aeval ![C (X : K[X]), (X : K[X][X]), 1] C0
def lead (p n : ℕ) (v : Fin 3) : w101995 K :=
  MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (v, 1) - (n : w101995 K) * MvPolynomial.X (v, 0) ^ p * MvPolynomial.X (2, 1)
def w276576 (p a N : ℕ) (q qs w020806 : K[X][X]) : w101995 K :=
  hom a N (2 * N * w601201 p a N) q + hom a N (2 * N * w601201 p a N - p * (2 * N * a + 1)) qs * lead p (2 * N * a) 1 +
    hom a N (2 * N * w601201 p a N - p * (2 * N + 1)) w020806 * lead p (2 * N) 0
def w352017 (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : w101995 K :=
  ∑ j, w330585 K (MvPolynomial.pderiv j (w857822 a N G) ^ p) * MvPolynomial.X (j, 1) + w330585 K C0
structure w733360 (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  hom : C0.IsWeightedHomogeneous (w831172 a N) (p * (2 * N * (a * N)))
  w849597 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (w857822 a N G) ^ p * MvPolynomial.X j ^ (p - 1) -
    w857822 a N G ^ (p - 1) * MvPolynomial.pderiv j (w857822 a N G)
end

def w944057 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (i : ℕ) : w101995 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w857822 a N G)).coeff i
def w439441 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (v129527 K w184290) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w317477 p w184290 K) (w687699 a N G m0 q)

def v743419 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G : (WittVector p K)[X][X]),
  v088177 a N G → ∃ C0, w733360 p a N (G.map (mapRingHom w933866)) C0 ∧
    w944057 p K a N G 0 = w330585 K (w857822 a N (G.map (mapRingHom w933866))) ∧ w944057 p K a N G 1 = w352017 p a N (G.map (mapRingHom w933866)) C0

def w450078 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N l : ℕ) (G : K[X][X])
  (C0 : MvPolynomial (Fin 3) K), v999155 a N l G → Irreducible G → w733360 p a N G C0 →
  ∃ b, w049288 p a N G b (w781207 C0) (w225675 G (derivative G))

def w112445 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), w049288 p a N G b (w781207 C0) Δ → w733360 p a N G C0 →
  w519127 p K (w352017 p a N G C0) = -(w330585 K (w857822 a N G) ^ (p - 1) * w519127 p K (w330585 K (w857822 a N G))) ∧
  (w519127 p K (w330585 K (w857822 a N G))).IsWeightedHomogeneous (w499190 (w831172 a N) p) (2 * N * (a * (N - 1))) ∧
  (w330585 K (w857822 a N G)).IsWeightedHomogeneous (w499190 (w831172 a N) p) (2 * N * (a * N)) ∧
  (w352017 p a N G C0).IsWeightedHomogeneous (w499190 (w831172 a N) p) (p * (2 * N * (a * N))) ∧
  ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (w330585 K (w857822 a N G)) = 0 → ξ (2, 0) ≠ 0 →
    Δ.eval (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) ≠ 0 →
    w672347 G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 ∧
      MvPolynomial.eval ξ (w519127 p K (w330585 K (w857822 a N G))) ≠ 0

def w817677 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), w049288 p a N G b (w781207 C0) Δ → w733360 p a N G C0 → 30 * a * N ^ 2 < p →
  ∀ q qs w020806 ρ R R' : K[X][X], w943200 p a N Δ (w456038 p N : ℤ) R R' → w654877 a (D.w601201 p a N : ℕ) q →
    w654877 a ((D.w601201 p a N : ℤ) - (a + 1) * p) qs → w654877 a ((D.w601201 p a N : ℤ) - 2 * p) w020806 →
    w654877 a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ → G ∣ C (Δ ^ p) * q - (R + w781207 C0 * ρ) →
    G ∣ C (Δ ^ p) * qs - derivative G ^ p * ρ → G ∣ C (Δ ^ p) * w020806 - (R' + D.v409239 G ^ p * ρ) →
    (w276576 p a N q qs w020806).IsWeightedHomogeneous (w499190 (w831172 a N) p) (2 * N * w601201 p a N) ∧
    hom a N (2 * N * Δ.natDegree) (C Δ) ^ p * w276576 p a N q qs w020806 ∈
      Ideal.span {MvPolynomial.X (2, 0) ^ (2 * N * w601201 p a N + 2 * N * w456038 p N), w330585 K (w857822 a N G), w352017 p a N G C0} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (w330585 K (w857822 a N G)) = 0 → MvPolynomial.eval ξ (w352017 p a N G C0) = 0 →
      ξ (2, 0) ≠ 0 →
      w672347 R (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) +
        w672347 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) *
          (MvPolynomial.eval ξ (lead p (2 * N) 0) / ξ (2, 0) ^ (p * (2 * N + 1))) ≠ 0 →
      MvPolynomial.eval ξ (w276576 p a N q qs w020806) ≠ 0

def w777685 : Prop := ∀ (p : ℕ) (K : Type) [Field K] (a N T δ n : ℕ) (Δ : K[X]), Δ ≠ 0 → Δ.natDegree ≤ δ →
  (hom a N (2 * N * Δ.natDegree) (C Δ)).IsWeightedHomogeneous (w499190 (w831172 a N) p) (2 * N * Δ.natDegree) ∧
  ∃ α β : w101995 K, MvPolynomial.X (0, 0) ^ (T * δ + n) =
      α * hom a N (2 * N * Δ.natDegree) (C Δ) ^ T + β * MvPolynomial.X (2, 0) ^ (2 * N * n) ∧
    α.IsWeightedHomogeneous (w499190 (w831172 a N) p) (2 * N * (T * δ + n - T * Δ.natDegree)) ∧
    β.IsWeightedHomogeneous (w499190 (w831172 a N) p) (2 * N * (T * δ))

def w330305 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ω : Fin 3 → ℕ) (eg D κ δ T e : ℕ)
  (w579066 w247127 Q w407988 : w101995 K), ω 2 = 1 → w519127 p K w579066 ≠ 0 → w519127 p K w247127 = -(w579066 ^ (p - 1) * w519127 p K w579066) →
  (w519127 p K w579066).IsWeightedHomogeneous (w499190 ω p) eg → w579066.IsWeightedHomogeneous (w499190 ω p) (eg + ω 1) →
  w247127.IsWeightedHomogeneous (w499190 ω p) (p * (eg + ω 1)) → Q.IsWeightedHomogeneous (w499190 ω p) D →
  w407988.IsWeightedHomogeneous (w499190 ω p) δ → w407988 ^ p * Q ∈ Ideal.span {MvPolynomial.X (2, 0) ^ (D + κ), w579066, w247127} →
  e ≤ T * (D + κ) →
  ∃ P A w465394 w926895 : w101995 K, P.IsWeightedHomogeneous (w499190 ω p) (T * D + 2 * p * eg) ∧
    (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ w579066 = 0 →
      MvPolynomial.eval ξ P = MvPolynomial.eval ξ (w519127 p K w579066) ^ (2 * p) * MvPolynomial.eval ξ Q ^ T) ∧
    w407988 ^ (p * T) * P = A * MvPolynomial.X (2, 0) ^ e + w465394 * w579066 ^ p + w926895 * w247127 ∧
    A.IsWeightedHomogeneous (w499190 ω p) (p * T * δ + (T * D + 2 * p * eg) - e) ∧
    w465394.IsWeightedHomogeneous (w499190 ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1)) ∧
    w926895.IsWeightedHomogeneous (w499190 ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1))

def v176865 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (r : Fin 2 → WittVector p (v129527 K w184290)) (m : K) (P A w465394 w926895 : v129527 K w184290) (e n c k : ℕ), m ≠ 0 →
  (r 1).coeff 0 = MvPolynomial.C m -
    (MvPolynomial.X (w074208 3 0) * MvPolynomial.X (w074208 0 0) + MvPolynomial.X (w074208 4 0) * MvPolynomial.X (w074208 2 0)) →
  P ∈ w271546 p w184290 K 1 c → A ∈ w271546 p w184290 K 1 c → w465394 ∈ w271546 p w184290 K 1 c → w926895 ∈ w271546 p w184290 K 1 c →
  MvPolynomial.X (w074208 2 0) ^ (p * e) * P =
    A * w199037 p w184290 K (MvPolynomial.X 0) ^ (n + 1) + w465394 * (r 0).coeff 0 ^ p + w926895 * (r 0).coeff 1 →
  1 ≤ k → 2 * (n + 1 + e) + c ≤ k →
  P ∈ (Submodule.span K {w199037 p w184290 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ w783971 p K 2 k r) * w271546 p w184290 K 1 k

def w271448 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (G : (WittVector p K)[X][X])
  (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
  (∀ i < 2, w647319 K (w944057 p K a N G i) = (w439441 p K a N G m0 0).coeff i) ∧
  (w439441 p K a N G m0 1).coeff 0 = MvPolynomial.C (w933866 m0) -
    (MvPolynomial.X (w074208 3 0) * MvPolynomial.X (w074208 0 0) + MvPolynomial.X (w074208 4 0) * MvPolynomial.X (w074208 2 0)) ∧
  (∀ P : w101995 K, ev K w184290 ζ (w647319 K P) = MvPolynomial.eval (w267009 ζ) P) ∧
  (MvPolynomial.eval ζ (w687699 a N G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (w267009 ζ) (w944057 p K a N G i) = 0) ∧
  (1 ≤ a → 1 ≤ N → ∀ (e : ℕ) (P : w101995 K), P.IsWeightedHomogeneous (w499190 (w831172 a N) p) e →
    w647319 K P ∈ w271546 p w184290 K (wt a N) ((e : ℝ) / (p * (2 * N))) ∧ w647319 K P ∈ w271546 p w184290 K 1 ((e : ℝ) / p)) ∧
  w199037 p w184290 K (MvPolynomial.X 0) = w647319 K (MvPolynomial.X (0, 0)) ^ p

def w819819 : Prop := w093960 → w261675 → v743419 → w450078 → w112445 → w817677 → w777685 → w330305 → v176865 →
  w271448 → w703221

end w439130.w660845
