module
public import P.M37276
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466

abbrev w228079 (r : ℕ) : Type := Fin (r + 1) → ℕ → ℝ → ℝ≥0

def w846005 {R : Type*} [CommRing R] (r : ℕ) (s : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i)

def w786356 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  (w846005 r s).mulVec Z

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

def w085783 {r : ℕ} (S : w911996 D) (n : ℕ) (a : w228079 r) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (v : ℤ) : W.M.F :=
  w883580.Cone.v896483 S n a fun ω => w786356 (v : ZMod (p ^ n)) (Z ω)

def w541456 {r : ℕ} (S : w911996 D) (n : ℕ) (a : w228079 r) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  w883580.Cone.v896483 S n (a ∘ Fin.rev) Z

abbrev v617641 : Type := Option ℤ

def v617641.v500975 (p : ℕ) : v617641 → OnePoint (ZMod p)
  | none => OnePoint.infty
  | some v => OnePoint.some (v : ZMod p)

def w497057 {r : ℕ} (S : w911996 D) (n : ℕ) (a : w228079 r) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) : v617641 → W.M.F
  | none => w541456 S n a Z
  | some v => w085783 S n a Z v

def w192414 {r : ℕ} (n : ℕ) (a : w228079 r) : Prop := ∀ i, w883580.w849085 n (a i)

def w518834 (p : ℕ) {r : ℕ} (a : w228079 r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ v383305 p, a i.succ j μ ≤ a i.castSucc j μ

def w768741 (p : ℕ) {r : ℕ} (a : w228079 r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ v383305 p, a i.castSucc j μ ≤ a i.succ j μ

def w948984 (p : ℕ) {r : ℕ} (a : w228079 r) : Prop :=
  w518834 p a ∧ ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ v383305 p, a i.castSucc (j + 1) μ ≤ a i.succ j μ

def w118923 (p : ℕ) {r : ℕ} (g : ℝ → ℝ≥0) (a : w228079 r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ v383305 p, a i.castSucc j μ ≤ a i.succ j μ + g μ

def w183652 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : w228079 r) : ℝ := ∑ i, w883580.Cone.v376252 p n (a i) (b i)

def w362081 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : w228079 r) : ℝ := w183652 p n a (b ∘ Fin.rev)

def w790473 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : w228079 r) : ℝ := ∑ i, w883580.Cone.v296260 p n (a i)

def w687699 (r : ℕ) (i : Fin (r + 1)) : ℝ := (r : ℝ) / 2 - i

def w852782 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : w228079 r) : ℝ :=
  2 * ∑ i, w687699 r i * ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (a i j)) (w883580.v036057 p fun μ => μ.toNNReal)

def v993865 (r n : ℕ) (γ : ℝ → ℝ≥0) : w228079 r := fun i => (r - (i : ℕ)) • w883580.Cone.w398937 n γ

def w978905 (r n : ℕ) (γ : ℝ → ℝ≥0) : w228079 r := fun _ => r • w883580.Cone.w398937 n γ

def w228431 {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Prop :=
  (∀ i, Antitone (c i)) ∧ ∀ i j, n ≤ j → c i j = 0

def w908345 {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : w228079 r := fun i j => c i j • w357961.w560388.w868153 U

def v133105 {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) × Fin n → ℝ≥0 :=
  fun q => c q.1 q.2 - c q.1 (q.2 + 1)

end w920300.w047857

