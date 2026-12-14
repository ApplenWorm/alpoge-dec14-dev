module

public import P.M23016
public import P.M90576

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

abbrev v174850 (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def w491520 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (v174850 n) (v174850 n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def w661994 (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (v174850 n) :=
  (w264436 fun m : v174850 n => z.step (R - m.1 0)).map (w491520 g n)
def w418327 (x : M.F) (c : ℝ) : ℝ := c * M.v296260 - x.v463997
def w287016 (x : M.F) (c : ℝ) : ℝ := (w225675 x ^ 2 - (2 * c - 1) * x.v463997 + c * (c - 1) * M.v296260) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def w582721 (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def w977391 (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (v343061 p)
def w252820 (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (v343061 p) v)
variable {p}
def w786367 (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  w252820 p fun t => t.elim z₀ (z j)
def w159905 (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  w252820 p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure w209440 (M : w322504.{0} K) where
  c : v174840 M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, w327685 (z j a) c.R
namespace w209440
variable (P : w209440 p M)
def E (n : ℕ) : M.Sub (v174850 n) := w661994 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, w661994 (w582721 p j a) (P.z j a) P.c.R n
variable [Infinite K]
def w006783 (j : OnePoint (ZMod p)) : M.F := w674138 (w977391 p K) (w786367 P.c.z P.z j) P.c.R OnePoint.infty
def w479898 (a b : ZMod p) : M.F := w674138 (w977391 p K) (w159905 P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (w272594 (w977391 p K) (w786367 P.c.z P.z j) P.c.R).v565840.w467236
  (w004295 OnePoint.infty) (by rw [w554659]; exact one_ne_zero) P.c
def v821188 : M.F := w674138 (w977391 p K) (w252820 p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end w209440
end w357961.w080701
