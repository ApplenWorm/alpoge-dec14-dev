module
public import P.M18810
public import P.M38783

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

inductive w304091 (G : Set W.M.F) : W.M.F → Prop
  | pt {x : W.M.F} : x ∈ G → w304091 G x
  | box {x y : W.M.F} : w304091 G x → w304091 G y → w304091 G (x ⊞₂ y)

def w038208 {r : ℕ} (I : Set ℝ) (t : w228079 r) : Prop := ∀ i j μ, μ ∉ I → t i j μ = 0

def w943132 {r : ℕ} (S : w911996 D) (n : ℕ) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (I : Set ℝ) : Set W.M.F :=
  {x | ∃ (t : w228079 r) (u : v617641), w192414 n t ∧ w038208 I t ∧ x = w497057 S n t Z u}

structure w325693 (p n : ℕ) where
  a : ℝ≥0
  lo : ℝ
  w675108 : ℕ
  b : ℕ → ℝ → ℝ≥0
  c : ℕ → ℝ → ℝ≥0
  a_pos : 0 < a
  w322709 : 2 ≤ lo
  w500043 : 3 * (a : ℝ) ≤ p * lo
  w795644 : w675108 ≤ n
  w118035 : w883580.w849085 w675108 b
  w510227 : w883580.w849085 w675108 c
  w478416 : ∀ j μ, b j μ ≤ 1
  w059639 : ∀ j μ, b j μ ≠ 0 → lo < μ ∧ μ ∈ v383305 p
  w966450 : ∀ j μ, c j μ ≠ 0 → lo < μ ∧ μ ∈ v383305 p
  w898692 : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ

def w118222 (a : ℝ) : Set ℝ := {μ | 0.76 * a ≤ μ}

def w721260 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ :=
  max 0 (6 * min (a * b j μ) μ - 3 * a * b j μ - 2 * μ)

def w186447 (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : w228079 r := fun i j =>
  (w118222 a).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2) + w721260 a b j μ * w687699 r i).toNNReal

def w861882 (a : ℝ) (B : Set ℝ) (e : ℕ) : Set ℝ := (B \ w118222 a) ∩ {μ | |a - e * μ| < μ / 3}

def w778375 (a : ℝ) (e : ℕ) (μ : ℝ) : ℝ := max 0 (μ - 3 * |a - e * μ|)

def w130026 (r : ℕ) (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (w675108 : ℕ) (B : Set ℝ) (e : ℕ) : w228079 r := fun i j =>
  (w861882 a B e).indicator fun μ =>
    if j < w675108 then (3 * a * ((c j μ : ℝ) + r / 2) + w778375 a e μ * w687699 r i).toNNReal else 0

def w884317 (a lo : ℝ) : Finset ℕ := (Finset.range (⌊3 * a / lo⌋₊ + 1)).filter Odd

def w058728 (a lo : ℝ) (B : Set ℝ) : Set ℝ := (w118222 a ∪ ⋃ e ∈ w884317 a lo, w861882 a B e)ᶜ

def w552469 (r : ℕ) (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : w228079 r := fun _ j =>
  (w058728 a lo B).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2)).toNNReal

open Classical in
def w129042 {n : ℕ} (L : w325693 p n) (B : Set ℝ) : Prop :=
  MeasurableSet B ∧ ∀ j μ, μ ∉ w118222 L.a → L.b j μ = if j < L.w675108 ∧ μ ∈ B then 1 else 0

def w474316 (S : w911996 D) {n : ℕ} (L : w325693 p n) (r : ℕ) (N : Finset (OnePoint (ZMod p)))
    (ℓ : OnePoint (ZMod p) → v617641) (y : OnePoint (ZMod p) → W.M.F) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n))
    (s : v617641) : W.M.F :=
  v812354 p N (fun v => w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.v500975 p)

def w739605 (p r n : ℕ) : ℝ := (r + 1) * r ^ 2 * n * Real.log p

end w920300.w651662
