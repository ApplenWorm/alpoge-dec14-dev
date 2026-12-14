module
public import P.M34069
public import P.M00513
public import P.M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

open Classical

section w626514

def w021946 (β : ℝ) (r : ℕ) : ℕ := ⌈60 * (r : ℝ) / β⌉₊

def w288658 (β : ℝ) (r : ℕ) : ℕ := w021946 β r + 2 * r

def w536569 (β : ℝ) (r : ℕ) : ℝ := (2 - β / 2) * w021946 β r / (3 * w288658 β r)

def w841399 (h : ℝ) : ℝ := 7 / 5 * h

def w716089 (h η : ℝ) (k : ℤ) : ℝ := h * Real.exp ((k + 1) * η)

def w185362 (h η β : ℝ) (k : ℤ) : Prop :=
  w841399 h * (1 - β) ≤ h * Real.exp (k * η) ∧ w716089 h η k ≤ w841399 h * (1 + β)

def w517947 (η : ℝ) : ℤ := ⌈Real.log 2 / η⌉

def w492065 (η : ℝ) (k₀ k : ℤ) : Prop := k₀ ≤ k ∧ k < w517947 η

def w851890 (h η : ℝ) (k₀ : ℤ) : Set ℝ :=
  {μ | h * Real.exp (k₀ * η) < μ ∧ μ ≤ h * Real.exp (w517947 η * η)}

end w626514

section w771790

variable (h η β : ℝ) (r : ℕ)

def w614566 (b c : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  (3 * w841399 h * (c + w021946 β r * b / 2) +
      max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) * ((w021946 β r : ℝ) / 2 - l)) /
    (3 * w841399 h * w288658 β r)

def w982898 (b c : w189047) (l : ℕ) : w189047 := fun j k =>
  Real.toNNReal (w614566 h β r (b j k) (c j k) l (w716089 h η k))

def w809602 (ω : w189047) (l : ℕ) : w189047 := w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l

variable (k₀ : ℤ)

def w858668 (ω : w189047) : w189047 := fun j k =>
  if w185362 h η β k then ω j k else if w492065 η k₀ k then (if j < r then 1 else 0) else 0

def w593578 (ω : w189047) : w189047 := fun j k =>
  if w185362 h η β k then (r : ℝ≥0) * ω j k
  else if w492065 η k₀ k then (if j < r then ((2 * r - j : ℕ) : ℝ≥0) else 0) else 0

def w137839 (ω : w189047) (l : ℕ) : w189047 := fun j k =>
  (((w021946 β r - l : ℕ) : ℝ≥0) * w858668 h η β r k₀ ω j k + w593578 h η β r k₀ ω j k) / (w288658 β r : ℝ≥0)

def w728383 (ω : w189047) (l : ℕ) : w189047 := fun j k =>
  if w185362 h η β k then w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k
  else if w492065 η k₀ k then
    (if j < r then Real.toNNReal ((2 - 4 / 5 * β) * w021946 β r / (3 * w288658 β r)) else 0)
  else 0

def w719490 (l : ℕ) : w189047 := fun ν k =>
  if w185362 h η β k then
    Real.toNNReal (w614566 h β r (max 0 (1 - (ν : ℝ) / r)) (r * max 0 (1 - (ν : ℝ) / r)) l (w716089 h η k) -
      w536569 β r)
  else 0

end w771790

section w851305

variable (Φ : Type) (β : ℝ) (r : ℕ)

abbrev w386538 : Type := (Φ × Fin (r + 1)) × Fin (w021946 β r + 1)

variable {Φ β r} (h η : ℝ) (k₀ : ℤ)

def w459410 (w914655 : Φ × Fin (r + 1) → w189047) : w386538 Φ β r → w189047 := fun x =>
  w809602 h η β r (w914655 x.1) x.2

def w053920 : w386538 Φ β r → w189047 := fun x => w728383 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) x.2

def w772776 : w386538 Φ β r → w189047 := fun x => w137839 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) x.2

def w934859 : w386538 Φ β r → w189047 := fun x j k => w719490 h η β r x.2 (x.1.2 + j) k

end w851305

section Map

variable {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

def w398373 (β : ℝ) (r : ℕ) (l : Fin (w021946 β r + 1)) : ℝ≥0 :=
  ((w021946 β r - l + r : ℕ) : ℝ≥0) / (w288658 β r : ℝ≥0)

def w379188 (q : ℕ) :
    w502244.Box (fun _ : w386538 Φ β r => q) ≃ (Fin (w021946 β r + 1) → w502244.Box fun _ : Φ × Fin (r + 1) => q) where
  toFun X l α := X (α, l)
  invFun Y x := Y x.2 x.1
  left_inv X := rfl
  right_inv Y := rfl

def v640107 {q : ℕ} [NeZero q] (y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)) :
    w889322 w (w502244.Box fun _ : w386538 Φ β r => q) :=
  v477383.v663963 (w379188 q) (v477383.w546029 _) (w889322.v361912 fun l => w889322.smul (w398373 β r l) y)

def w803705 {q : ℕ} [NeZero q] (v : v617641) (q' : ℕ) [NeZero q'] (Y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q)) :
    w889322 w (w502244.Box fun _ : w386538 Φ β r => q') :=
  w889322.smul ((w288658 β r : ℝ≥0)⁻¹)
    (v173046.v493246 (fun _ : w386538 Φ β r => q') v (2 * r : ℝ≥0) (w889322.smul (w288658 β r : ℝ≥0) Y))

def w592841 : Fin 3 → ℤ := ![1, 2, -1]

theorem w073045 : Function.Injective w592841 := by
  unfold Function.Injective w592841
  decide

def w655082 (h : ℝ) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q'] (R₀ : ℕ)
    (Y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q)) : w889322 w (w502244.Box fun _ : w386538 Φ β r => q') :=
  v477383.w482450 w073045 (0, 1) (Real.toNNReal (w841399 h * w288658 β r)) R₀ fun i =>
    w803705 (some (w592841 i)) q' Y

end Map

section Hyp

structure v037641 (h η β : ℝ) (r : ℕ) (k₀ : ℤ) : Prop where
  h_pos : 0 < h
  w751549 : 0 < β
  w496059 : β ≤ 1 / 20
  w890138 : 0 < η
  w551512 : η ≤ β / 100
  w879364 : 1 ≤ r
  w721048 : k₀ ≤ 0

end Hyp

end w920300.v468098
