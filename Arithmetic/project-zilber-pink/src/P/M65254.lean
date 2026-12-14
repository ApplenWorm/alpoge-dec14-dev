module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section

namespace w439130.v587466

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

variable (B) in
def w667821 (y : ι → K) (c : ι) : Subalgebra B K := Algebra.adjoin B (Set.range fun a => y a / y c)

variable (B) in
def w189907 (y : ι → K) (m : ℕ) : Submodule B K := Submodule.span B (Set.range y) ^ m

variable (B) in
def w371276 (y : ι → K) : Prop :=
  ∀ G : MvPolynomial ι B, aeval y G = 0 → ∀ m, aeval y (homogeneousComponent m G) = 0

variable (B) in
def w593093 (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ b ∈ w189907 B y m, (∀ c, b / y c ^ m ∈ I • (w667821 B y c).toSubmodule) → b ∈ I • w189907 B y m

variable (B) in
def w623963 (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ t : ι → K, (∀ c, t c ∈ w667821 B y c) →
    (∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (w667821 B y c ⊔ w667821 B y c').toSubmodule) →
      ∃ b ∈ w189907 B y m, ∀ c, b / y c ^ m - t c ∈ I • (w667821 B y c).toSubmodule

variable (B ν g) in
structure w126505 (y : ι → K) where
  deriv : Fin g → Derivation B K K
  w526046 : ν → Fin g → K
  volume : K
  minor : (Fin g → ν) → B
  w171474 : ∀ E, algebraMap B K (minor E) = volume * (Matrix.of fun i j => w526046 (E i) j).det
  w161953 : Ideal.span (Set.range minor) = ⊤
  wronskian : ∀ a b, (fun j => y b * deriv j (y a) - y a * deriv j (y b)) ∈
    Submodule.span B {v | ∃ w ∈ w189907 B y 2, ∃ e, v = w • w526046 e}
  gradient : ∀ c e, y c ^ 4 • w526046 e ∈
    Submodule.span B {v | ∃ w ∈ w189907 B y 2, ∃ a b, v = w • fun j => y b * deriv j (y a) - y a * deriv j (y b)}

namespace w126505

variable {y : ι → K} (P : w126505 B ν g y)

def w810337 (E : Fin g → ν) (i j : Fin g) : K :=
  P.volume * ((Matrix.of fun i j => P.w526046 (E i) j).updateRow i (Pi.single j 1)).det

def field (E : Fin g → ν) (i : Fin g) : Derivation B K K := ∑ j, P.w810337 E i j • P.deriv j

def v882934 (c : ι) (I : Fin g → ι) : K := P.volume * (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det

def v577474 (c : ι) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → w667821 B y c), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (w667821 B y c) (v i) = 0

end w126505

end w439130.v587466
