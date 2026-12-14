import P.M21349

noncomputable section
namespace w403962.w897473
open Polynomial

abbrev w292256 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

def w579048 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (w292256 K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

def v545052 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] w292256 K :=
  MvPolynomial.rename fun j => (j, 0)

def w814969 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

def w804696 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p)
    * w814969 a v.1

def w324745 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]

def w206176 (Δ : w439130.D.w387038 K) : K[X] := MvPolynomial.aeval ![(1 : K[X]),
    (Polynomial.X : K[X])] Δ

def w295700 (G : (w439130.D.w387038 K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

def w087833 (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C
    (Polynomial.X : K[X])] C0

def w456546 (a e : ℕ) (u : K[X][X]) : w292256 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : w292256 K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

def w916587 (p : ℕ) : w292256 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

def w730362 (p a : ℕ) : w292256 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : w292256 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

def w534477 (p a N : ℕ) (q qs w020806 : K[X][X]) : w292256 K :=
  w456546 a (w218196 p a N) q +
    w456546 a (w218196 p a N - (a + 1) * p) qs * w730362 p a +
    w456546 a (w218196 p a N - 2 * p) w020806 * w916587 p

end

def w267699 {B : Type} [CommRing B] (w120220 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => w120220 u
  | j + 2 => g * w120220 (w267699 w120220 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (w120220 g * w267699 w120220 g u (j + 1))

def w514587 (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (w120220 : Derivation K B B)
    (g w579066 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-w579066) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * w267699 w120220 g u j

def w388448 (p : ℕ) (K : Type) [CommRing K] : Derivation K (w292256 K) (w292256 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (w292256 K)
    (w292256 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : w292256 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (w292256 K)
        (w292256 K))

structure w789119 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (w486039 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  w396925 : w603371 a N w486039
  w622568 : ∃ (α β : K) (lam : w439130.D.w387038 K),
    w037869 a N (w486039.map (MvPolynomial.map w186276)) α β lam
  w246636 : MvPolynomial.eval ![0, 1] (w439130.D.v163401 (w486039.map
    (MvPolynomial.map w186276))
    (derivative (w486039.map (MvPolynomial.map w186276)))) ≠ 0
  w986610 : C0.IsWeightedHomogeneous (w814969 a) (p * (a * N))
  w147215 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w579048 p K)
      (w324745 w486039)).coeff 1 =
    ∑ j, v545052 K (MvPolynomial.pderiv j
        (MvPolynomial.map w186276 (w324745 w486039)) ^ p) * MvPolynomial.X (j, 1) +
      v545052 K C0
  w589898 : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map w186276 (w324745 w486039)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map w186276 (w324745 w486039) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map w186276 (w324745 w486039))

def w840739 : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (w486039 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), w789119 p K a N w486039 C0 → 12 * a * N ^ 2 < p →
  w193718 p a N (w295700 (w486039.map (MvPolynomial.map w186276))) b (w087833 C0)
    (w206176 (w439130.D.v163401 (w486039.map (MvPolynomial.map w186276))
      (derivative (w486039.map (MvPolynomial.map w186276))))) →
  ∀ q qs w020806 R R' : K[X][X],
    w660772 p (w295700 (w486039.map (MvPolynomial.map w186276))) b
      (w087833 C0)
      (w206176 (w439130.D.v163401 (w486039.map (MvPolynomial.map w186276))
        (derivative (w486039.map (MvPolynomial.map w186276))))) q qs w020806 R R' →
    w532386 p a N (w845526 p N : ℤ) R R' →
    w476273 a (w218196 p a N : ℕ) q →
    w476273 a ((w218196 p a N : ℤ) - (a + 1) * p) qs →
    w476273 a ((w218196 p a N : ℤ) - 2 * p) w020806 →
    (w534477 p a N q qs w020806).IsWeightedHomogeneous (w804696 a p)
      (w218196 p a N) ∧
    v545052 K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (w439130.D.v163401 (w486039.map (MvPolynomial.map w186276))
          (derivative (w486039.map (MvPolynomial.map w186276))))) ^ p *
        w534477 p a N q qs w020806 ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (w218196 p a N + w845526 p N),
        v545052 K (w324745 (w486039.map (MvPolynomial.map w186276))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w579048 p K)
          (w324745 w486039)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (v545052 K (w324745 (w486039.map
        (MvPolynomial.map w186276)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (w579048 p K) (w324745 w486039)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (w439130.D.v163401 (w486039.map
        (MvPolynomial.map w186276))
        (derivative (w486039.map (MvPolynomial.map w186276)))) ≠ 0 →
      w640416 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        w640416 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (w916587 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (w534477 p a N q qs w020806) ≠ 0

end w403962.w897473
