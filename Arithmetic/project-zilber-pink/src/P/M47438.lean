import P.M98518

noncomputable section
namespace w439130.D
open Polynomial w357961.w560388.w846893

def w642895 : Fin 3 → Fin 5 := ![0, 1, 2]

def w074208 (l : Fin 5) (j : Fin 2) : v973332 w184290 := ⟨(l, (j : ℕ)), j.isLt⟩

def w647319 (K : Type) [CommRing K] : w101995 K →ₐ[K] v129527 K w184290 := MvPolynomial.rename fun v => w074208 (w642895 v.1) v.2

def w267009 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (w642895 v.1)).coeff v.2

def w439441 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (v129527 K w184290) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w317477 p w184290 K) (w687699 G m0 q)

def w289551 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    w101995 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 G)).coeff i

def w403565 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    w977590 a N G →
    (w925569 G).IsWeightedHomogeneous (w850106 a) (a * N) ∧
    MvPolynomial.map w933866 (w925569 G) = w925569 (G.map (MvPolynomial.map w933866)) ∧
    (∀ i < 2, w647319 K (w289551 p K G i) = (w439441 p K G m0 0).coeff i) ∧
    (w439441 p K G m0 1).coeff 0 = MvPolynomial.C (w933866 m0) -
      (MvPolynomial.X (w074208 3 0) * MvPolynomial.X (w074208 0 0) + MvPolynomial.X (w074208 4 0) * MvPolynomial.X (w074208 2 0)) ∧
    (∀ P : w101995 K, ev K w184290 ζ (w647319 K P) = MvPolynomial.eval (w267009 ζ) P) ∧
    (MvPolynomial.eval ζ (w687699 G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (w267009 ζ) (w289551 p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : w101995 K), P.IsWeightedHomogeneous (w231367 a p) e →
      w647319 K P ∈ w271546 p w184290 K (wt a) ((e : ℝ) / p) ∧ w647319 K P ∈ w271546 p w184290 K 1 ((e : ℝ) / p)) ∧
    w199037 p w184290 K (MvPolynomial.X 0) = w647319 K (MvPolynomial.X (0, 0)) ^ p

def w112445 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (w486039 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N w486039 C0 → (w925569 w486039).IsWeightedHomogeneous (w850106 a) (a * N) →
    w049288 p a N (w308761 (w486039.map (MvPolynomial.map w933866))) b (w836335 C0)
      (w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866))))) →
    (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866)))).IsHomogeneous
      (a * N * (N - 1)) →
    w519127 p K (w289551 p K w486039 1) = -(w330585 K (w925569 (w486039.map (MvPolynomial.map w933866))) ^ (p - 1) *
      w519127 p K (w330585 K (w925569 (w486039.map (MvPolynomial.map w933866))))) ∧
    (w519127 p K (w330585 K (w925569 (w486039.map (MvPolynomial.map w933866))))).IsWeightedHomogeneous (w231367 a p) (a * (N - 1)) ∧
    (w330585 K (w925569 (w486039.map (MvPolynomial.map w933866)))).IsWeightedHomogeneous (w231367 a p) (a * N) ∧
    (w289551 p K w486039 1).IsWeightedHomogeneous (w231367 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (w330585 K (w925569 (w486039.map (MvPolynomial.map w933866)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866)))) ≠ 0 →
      w672347 (w308761 (w486039.map (MvPolynomial.map w933866))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (w519127 p K (w330585 K (w925569 (w486039.map (MvPolynomial.map w933866))))) ≠ 0)

def w208639 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (w579066 w247127 Q : w101995 K) (Δ : MvPolynomial (Fin 2) K), w614120 → w620066 → w057847 → 1 ≤ a → 1 ≤ N →
    w519127 p K w579066 ≠ 0 → w519127 p K w247127 = -(w579066 ^ (p - 1) * w519127 p K w579066) →
    (w519127 p K w579066).IsWeightedHomogeneous (w231367 a p) (a * (N - 1)) → w579066.IsWeightedHomogeneous (w231367 a p) (a * N) →
    w247127.IsWeightedHomogeneous (w231367 a p) (p * (a * N)) → Q.IsWeightedHomogeneous (w231367 a p) (w601201 p a N) →
    Δ.IsHomogeneous δ →
    w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (w601201 p a N + w456038 p N), w579066, w247127} →
    ∃ P A w465394 w926895 : w101995 K, P.IsWeightedHomogeneous (w231367 a p) (p * v989661 a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ w579066 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (w519127 p K w579066) ^ (2 * p) * MvPolynomial.eval ξ Q ^ w355979 a N) ∧
      w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * w355979 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (v989661 a N + 1)) + w465394 * w579066 ^ p + w926895 * w247127 ∧
      A.IsWeightedHomogeneous (w231367 a p) (p * (w355979 a N * δ + v989661 a N) - p * (v989661 a N + 1)) ∧
      w465394.IsWeightedHomogeneous (w231367 a p) (p * (w355979 a N * δ + v989661 a N) - p * (a * N)) ∧
      w926895.IsWeightedHomogeneous (w231367 a p) (p * (w355979 a N * δ + v989661 a N) - p * (a * N))

def w980542 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (v129527 K w184290)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A w465394 w926895 : v129527 K w184290)
    (δ T n c k : ℕ), w183784 → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (w074208 3 0) * MvPolynomial.X (w074208 0 0) + MvPolynomial.X (w074208 4 0) * MvPolynomial.X (w074208 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ w271546 p w184290 K 1 n → A ∈ w271546 p w184290 K 1 c → w465394 ∈ w271546 p w184290 K 1 c → w926895 ∈ w271546 p w184290 K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (w074208 0 0), MvPolynomial.X (w074208 2 0)] Δ ^ (p * T) * P =
      A * w199037 p w184290 K (MvPolynomial.X 0) ^ (n + 1) + w465394 * (r 0).coeff 0 ^ p + w926895 * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {w199037 p w184290 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ w783971 p K 2 k r) * w271546 p w184290 K 1 k

end w439130.D
