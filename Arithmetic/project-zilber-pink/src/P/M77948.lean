import Mathlib
import P.M62824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M

open MvPolynomial

noncomputable section

def w279570 {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def w227202 : Matrix (Fin 3) (Fin 3) (w550267 k) := w279570 (w192082 k) (w234395 k)

def V : Fin 3 → Derivation k (w550267 k) (w550267 k) := ![e k, h k, w511031 k]

def w645909 : Fin 3 → Fin 5 := ![2, 3, 4]

def w374157 : Matrix (Fin 3) (Fin 3) (w550267 k) := Matrix.of fun m i => V k m (X (w645909 i))

end Ring

def w098693 (δ : Derivation ℚ (w550267 ℚ) (w550267 ℚ)) (u : PowerSeries (w550267 ℚ)) : PowerSeries (w550267 ℚ) :=
  PowerSeries.mk fun j => δ (PowerSeries.coeff j u)

def w917679 (b : w550267 ℚ) : PowerSeries (w550267 ℚ) :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ((D ℚ)^[j] b)

noncomputable def w637756 : ℕ → Matrix (Fin 3) (Fin 3) (w550267 ℚ)
  | 0 => 1
  | j + 1 => (w637756 j).map (D ℚ) + w637756 j * w227202 ℚ

def w760293 : Matrix (Fin 3) (Fin 3) (PowerSeries (w550267 ℚ)) :=
  Matrix.of fun m k => PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • w637756 j m k

def w585534 : Prop := ∀ (k : Type) [CommRing k] (b : w550267 k), D k (e k b) - e k (D k b) = w234395 k * h k b

def w438868 : Prop := ∀ (k : Type) [CommRing k] (b : w550267 k),
  D k (h k b) - h k (D k b) = -2 * w192082 k * e k b + 2 * w234395 k * w511031 k b

def w341042 : Prop := ∀ (k : Type) [CommRing k] (b : w550267 k), D k (w511031 k b) - w511031 k (D k b) = -(w192082 k * h k b)

def w565485 : Prop := ∀ (k : Type) [CommRing k], (w374157 k).det = 24 * v601280 k

def w036453 : Prop := ∀ (k : Type) [CommRing k], D k (w575353 k) = -2 * w192082 k * (2 * w545725 k - 1) * w575353 k

def w723016 : Prop :=
  w760293.map (PowerSeries.derivative (R := w550267 ℚ)) =
    w760293.map (w098693 (D ℚ)) + w760293 * (w227202 ℚ).map (PowerSeries.C (R := w550267 ℚ))

def w111495 : Prop := w760293.map (PowerSeries.derivative (R := w550267 ℚ)) = (w227202 ℚ).map w917679 * w760293

def w383623 : Prop := ∀ (k : Fin 3) (b : w550267 ℚ),
  w098693 (V ℚ k) (w917679 b) = ∑ m : Fin 3, w760293 m k * w917679 (V ℚ m b)

def w791966 : Prop :=
  PowerSeries.coeff 0 (w760293 0 2) = 0 ∧ PowerSeries.coeff 1 (w760293 0 2) = 0 ∧
    PowerSeries.coeff 2 (w760293 0 2) = w192082 ℚ ^ 2

def w064955 : Prop := w585534 ∧ w438868 ∧ w341042 ∧ w565485 ∧ w036453 ∧ w723016 ∧ w111495 ∧ w383623 ∧ w791966

section w192698

variable {w927159 K : Type*} [Field w927159] [Field K] [Algebra w927159 K]

def w934579 (l : K) : Matrix (Fin 3) (Fin 3) K := w279570 (w733392.a l) (1 / 2)

def w192698 (s : K) (w396367 : Derivation w927159 K K) (l : K) : Prop :=
  Transcendental w927159 s ∧ Module.Finite (IntermediateField.adjoin w927159 {s}) K ∧
    w396367 l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def w120220 (w396367 : Derivation w927159 K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => w396367 (n i) - w396367 l * Matrix.mulVec (w934579 l) n i

def w268184 (w396367 : Derivation w927159 K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, w120220 w396367 l n, w120220 w396367 l (w120220 w396367 l n)] : Fin 3 → Fin 3 → K) j i

def w224396 (d : Derivation w927159 K K) (y : Fin 5 → K) (n : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, d (y (w645909 i)) =
    d (y 0) * aeval y (D ℤ (X (w645909 i))) + ∑ m : Fin 3, n m * aeval y (V ℤ m (X (w645909 i)))

end w192698

def v773960 : Prop :=
  ∀ (w927159 K : Type) [Field w927159] [CharZero w927159] [Field K] [Algebra w927159 K]
    (s : K) (w396367 : Derivation w927159 K K) (l l' : K), w192698 s w396367 l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map w396367 = w396367 l' • (w934579 l' * Ψ) - w396367 l • (Ψ * w934579 l) → Ψ 0 2 = 0

def w654583 : Prop :=
  ∀ (w927159 K : Type) [Field w927159] [CharZero w927159] [Field K] [Algebra w927159 K]
    (s : K) (w396367 : Derivation w927159 K K) (l : K), w192698 s w396367 l →
    ∀ n : Fin 3 → K, n ≠ 0 → (w268184 w396367 l n).det ≠ 0

end

end w733392.M
