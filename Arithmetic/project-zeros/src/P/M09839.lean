module

public import P.M64885
public import P.M82320

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w137839

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

variable (h η β : ℝ) (r : ℕ) (k₀ : ℤ)

def w714283 : ℝ≥0 := Real.toNNReal (w841399 h * w288658 β r)

def w495364 (i l : ℕ) : w189047 := fun j k =>
  (((w021946 β r - l : ℕ) : ℝ≥0) * w858668 h η β r k₀ (v599355.w929785 r η k₀ i) j k + w593578 h η β r k₀ (v599355.w929785 r η k₀ i) j k) /
    (((w021946 β r - l : ℕ) : ℝ≥0) + 2 * r)

def w763547 (i l : ℕ) : ℕ → ℝ → ℝ≥0 := (w495364 h η β r k₀ i l).w321324 h η

open Classical in
def w155692 : ℕ → ℝ → ℝ≥0 :=
  w189047.w321324 (fun j k => if j < r ∧ w492065 η k₀ k then 1 else 0) h η

def w923560 (sc : w816080) (w683295 US : ℝ) (w272274 Q : ℕ) : Prop :=
  (4 : ℝ) ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 ∧ w683295 ≤ Real.log w272274 ∧ Real.log w272274 ≤ US ∧
    2 * Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q

def w919121 (Φ : Type) (Q : ℕ) :
    w502244.Box (fun _ : w386538 Φ β r => Q) ≃ (Φ × Fin (r + 1) → w502244.Box fun _ : Unit × Fin (w021946 β r + 1) => Q) where
  toFun X α b := X (α, b.2)
  invFun Y x := Y x.1 ((), x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def w119364 (sc : w816080) : ℕ := ⌈w841399 h * w288658 β r * sc.G ^ 2⌉₊ + 2

def w683382 {w : w883580.w178017} {sc : w816080} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {w272274 : ℕ} [NeZero w272274] (Q : ℕ) [NeZero Q]
    (J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)) :
    w889322 w (w502244.Box fun _ : Unit × Fin (w021946 β r + 1) => Q) :=
  v477383.w482450 w073045 (0, 1) (w714283 h β r) (w119364 h β r sc) fun v =>
    w889322.smul ((w288658 β r : ℝ≥0)⁻¹)
      (v173046.v493246 (fun _ : Unit × Fin (w021946 β r + 1) => Q) (some (w592841 v)) (2 * r : ℝ≥0)
        (v173046.w782227 (Q := fun _ : Unit × Fin (w021946 β r + 1) => w272274) (2 * r : ℝ≥0) fun b => J (α, b.2)))

open Classical in
def w045136 (w : w883580.w178017) (n i : ℕ) (P : Nat.Primes)
    (E : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ •
    v812354 (P : ℕ) (Finset.univ.image fun v : Fin 3 => v617641.v500975 (P : ℕ) (some (w592841 v)))
      (v173046.w726541 (w := w) P n w592841 (fun v => some (w592841 v)) (w714283 h β r) (fun _ => (w288658 β r : ℝ≥0)⁻¹)
        (fun _ => (2 * r : ℝ≥0)) (fun _ b => w763547 h η β r k₀ i (b.2 : ℕ)) E)
      (v173046.w917994 (P : ℕ) (0, 1))

end w920300.v468098.w137839
