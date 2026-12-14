import P.M28426

noncomputable section
namespace w439130.D
open Polynomial

abbrev w101995 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def w991243 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (w101995 K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def w330585 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] w101995 K := MvPolynomial.rename fun j => (j, 0)
def w850106 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def w231367 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * w850106 a v.1
def w925569 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def w940678 (Δ : w387038 K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def w308761 (G : (w387038 K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def w836335 (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def w662726 (a e : ℕ) (u : K[X][X]) : w101995 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : w101995 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def v999912 (p : ℕ) : w101995 K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def w841735 (p a : ℕ) : w101995 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : w101995 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def w276576 (p a N : ℕ) (q qs w020806 : K[X][X]) : w101995 K :=
  w662726 a (w601201 p a N) q + w662726 a (w601201 p a N - (a + 1) * p) qs * w841735 p a + w662726 a (w601201 p a N - 2 * p) w020806 * v999912 p
end

def v424999 {B : Type} [CommRing B] (w120220 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => w120220 u
  | j + 2 => g * w120220 (v424999 w120220 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (w120220 g * v424999 w120220 g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (w120220 : Derivation K B B) (g w579066 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-w579066) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * v424999 w120220 g u j
def w519127 (p : ℕ) (K : Type) [CommRing K] : Derivation K (w101995 K) (w101995 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (w101995 K) (w101995 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : w101995 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (w101995 K) (w101995 K))

def w845492 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (w850106 a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (w850106 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) f).coeff 0 = w330585 K (MvPolynomial.map w933866 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) f).coeff 1 =
      ∑ j, w330585 K (MvPolynomial.pderiv j (MvPolynomial.map w933866 f) ^ p) * MvPolynomial.X (j, 1) + w330585 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map w933866 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map w933866 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map w933866 f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (w486039 : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : w977590 a N w486039
  data : ∃ (α β : K) (lam : w387038 K), w290340 a N (w486039.map (MvPolynomial.map w933866)) α β lam
  w675595 : MvPolynomial.eval ![0, 1] (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (w850106 a) (p * (a * N))
  w247127 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1 =
      ∑ j, w330585 K (MvPolynomial.pderiv j (MvPolynomial.map w933866 (w925569 w486039)) ^ p) * MvPolynomial.X (j, 1) + w330585 K C0
  w849597 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map w933866 (w925569 w486039)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map w933866 (w925569 w486039) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map w933866 (w925569 w486039))

def w029816 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (w486039 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N w486039 C0 →
  ∃ b : K[X][X], w049288 p a N (w308761 (w486039.map (MvPolynomial.map w933866))) b (w836335 C0)
    (w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866)))))

def w840739 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (w486039 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N w486039 C0 → 12 * a * N ^ 2 < p →
  w049288 p a N (w308761 (w486039.map (MvPolynomial.map w933866))) b (w836335 C0)
    (w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866))))) →
  ∀ q qs w020806 R R' : K[X][X],
    v208099 p (w308761 (w486039.map (MvPolynomial.map w933866))) b (w836335 C0)
      (w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866))))) q qs w020806 R R' →
    w943200 p a N (w456038 p N : ℤ) R R' → w654877 a (w601201 p a N : ℕ) q → w654877 a ((w601201 p a N : ℤ) - (a + 1) * p) qs →
    w654877 a ((w601201 p a N : ℤ) - 2 * p) w020806 →
    (w276576 p a N q qs w020806).IsWeightedHomogeneous (w231367 a p) (w601201 p a N) ∧
    w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2]
            (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866))))) ^ p * w276576 p a N q qs w020806 ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (w601201 p a N + w456038 p N), w330585 K (w925569 (w486039.map (MvPolynomial.map w933866))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (w330585 K (w925569 (w486039.map (MvPolynomial.map w933866)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w925569 w486039)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866)))) ≠ 0 →
      w672347 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        w672347 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (v999912 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (w276576 p a N q qs w020806) ≠ 0

def w614120 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (w120220 : Derivation K B B) (g w579066 w247127 : B), g ≠ 0 → w120220 w579066 = g → w120220 w247127 = -(w579066 ^ (p - 1) * g) →
  (∀ c u : B, w120220 c = 0 → proj p w120220 g w579066 (c * u) = c * proj p w120220 g w579066 u) ∧
  (∀ u v : B, proj p w120220 g w579066 (u + v) = proj p w120220 g w579066 u + proj p w120220 g w579066 v) ∧
  (∀ u : B, proj p w120220 g w579066 u - g ^ (2 * p) * u ∈ Ideal.span {w579066}) ∧
  (∀ E : B, proj p w120220 g w579066 (w579066 * E) ∈ Ideal.span {w579066 ^ p, w247127} ∧ proj p w120220 g w579066 (w247127 * E) ∈ Ideal.span {w579066 ^ p, w247127})

def w620066 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g w579066 u : w101995 K),
  g.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) eg → w579066.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) e →
  (proj p (w519127 p K) g w579066 u).IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) (e + 2 * p * eg)

def w057847 : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def w183784 : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def w372900 : Prop := w399559 → w999544 → w003172 → w075576 → w556601 → w792882 → w093960 → w172429 → w845492 → w029816 → w840739 → w614120 → w620066 → w057847 → w183784 → w703221

theorem w839904 (h0 : w399559) (w918091 : w999544) (h1 : w003172) (h2 : w075576) (h3 : w556601) (h4 : w792882) (h5 : w093960) (w911673 : w172429) (h7 : w845492)
    (w376869 : w029816) (w004267 : w840739) (w754179 : w614120) (w830030 : w620066) (w206190 : w057847) (w736717 : w183784) (h12 : w372900) : w703221 :=
  h12 h0 w918091 h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w830030 w206190 w736717

end w439130.D
