module
public import P.M77348

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

def w856334 (d : ℕ) (q : R[X][Y]) : Prop :=
  ∀ i j : ℕ, (q.coeff j).coeff i ≠ 0 → i + j ≤ d

def w853463 [Algebra R S] (d : ℕ) (q : R[X][Y]) (w u v : S) : S :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j * w ^ (d - i - j)

def w368040 (R : Type) [CommRing R] (c : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ c → (i : R) ≠ 0

def w807636 {io : Type} [Fintype io] {c : ℕ} (e : io → S) (la : io → Fin (c + 1)) : S :=
  ∑ a, ((la a : ℕ) : S) * e a

def w104117 (R : Type) [CommRing R] [Algebra R S] {io : Type} (e : io → S) (m : ℕ) :
    Submodule R S :=
  (MvPolynomial.homogeneousSubmodule io R m).map (MvPolynomial.aeval e).toLinearMap

def w650994 (n : ℕ) (G : R[X][Y]) : R[X] :=
  resultant G (derivative G) n (n - 1)

def w106220 [Algebra ℚ R] (r : ℕ) (B : R[X]) : R[X] :=
  Matrix.charpoly (Matrix.of fun i j : Fin r =>
    ((B * X ^ (j : ℕ)) %ₘ (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B)).coeff i)

def w850227 [Algebra ℚ R] : ℕ → R[X] → R[X]
  | 0, _ => X
  | r + 1, B => (w850227 r (w106220 r B)).comp B

def w128588 [Algebra ℚ R] : (r : ℕ) → R[X] → Fin r → R
  | 0, _ => Fin.elim0
  | r + 1, B => Fin.cons ((w850227 r (w106220 r B)).eval 0) (w128588 r (w106220 r B))

def w038230 {F : Type} [Field F] (r : ℕ) (N : F[X]) : F[X] :=
  X ^ (r - N.natDegree) * (N * C N.leadingCoeff⁻¹)

end Algebra

section w569116

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def w279540 (A : w385141 k L) (s : L) (P : v921748 k L) : Prop :=
  P.1 s = WithZero.exp (A P)

structure w309741 (x y : L) (G : k[X][Y]) : Prop where
  transcendental : Transcendental k x
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  w477668 : adjoin k {x, y} = ⊤
  natDegree_eq : G.natDegree = finrank k⟮x⟯ L

def w966096 (x y : L) (G : k[X][Y]) (P : v921748 k L) : Prop :=
  P.1 x ≤ 1 ∧ P.1 (aevalAeval x y (derivative G)) = 1

def w125730 (s : Fin 3 → L) : L := s 1 / s 0

def w949413 (s : Fin 3 → L) : L := s 2 / s 0

structure w449565 (A : w385141 k L) (s : Fin 3 → L) : Prop where
  mem : ∀ i, s i ∈ w169090 A
  free : ∀ P, w279540 A (s 0) P ∨ w279540 A (s 1) P
  transcendental : Transcendental k (w125730 s)
  w477668 : adjoin k {w125730 s, w949413 s} = ⊤

structure w788771 (A : w385141 k L) (s : Fin 3 → L) (G : k[X][Y]) : Prop extends w449565 A s where
  w284285 : w309741 (w125730 s) (w949413 s) G
  w639936 : w856334 G.natDegree G
  w346957 : w903725 k (w125730 s)

def w984198 (s : Fin 3 → L) (G : k[X][Y]) : L :=
  s 0 ^ G.natDegree * aevalAeval (w125730 s) (w949413 s) (derivative G)

def w816767 {io : Type} [Fintype io] {c : ℕ} (e : io → L) (la : Fin 3 → io → Fin (c + 1)) :
    Fin 3 → L :=
  fun i => w807636 e (la i)

end w569116

end w439130.w250134
