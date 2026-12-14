module

public import P.M18644
public import P.M13756

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

structure w533285 (p n : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : Prop where
  measurable : Measurable f
  le : ∀ μ, f μ ≤ n
  w695988 : ∀ μ, μ ∉ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) → f μ = 0
  w551077 : Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ v383305 p

def v777704 (f : ℝ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if j < f μ then 1 else 0

def w683893 {m : ℕ} (c : Fin (m + 1) → ℕ) (f : ℝ → ℕ) : w228079 m := fun i => c i • v777704 f

def w592841 (p : ℕ) : Finset (OnePoint (ZMod p)) := by
  classical
  exact {v617641.v500975 p (some (-1)), v617641.v500975 p (some (-2)), v617641.v500975 p none}

def w741632 (S : w911996 D) (n : ℕ) {q : ℕ} (t₁ t₂ t₃ : w228079 q) (Z : w131897 → Fin (q + 1) → ZMod (p ^ n)) :
    OnePoint (ZMod p) → W.M.F := by
  classical
  exact fun v => if v = v617641.v500975 p none then w497057 S n t₃ Z none
    else if v = v617641.v500975 p (some (-2)) then w497057 S n t₂ Z (some (-2)) else w497057 S n t₁ Z (some (-1))

def v475459 (S : w911996 D) (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (f : ℝ → ℕ) (Z : w131897 → Fin (m + 1) → ZMod (p ^ n)) : W.M.F :=
  ϖ⁻¹ • v812354 p (w592841 p)
    (w741632 S n (ϖ • w683893 (fun i => 3 * (m - i)) f) (ϖ • w683893 (fun i => 3 * (m - i)) f)
      (ϖ • w683893 (fun i => 4 * (m - i + k)) f) Z) (v617641.v500975 p (some 0))

def w313887 (r m k : ℕ) (f : ℝ → ℕ) : w228079 m :=
  fun i j μ => if (i : ℕ) + j < f μ then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0

def w229600 (r : ℕ) (f : ℝ → ℕ) : w228079 r :=
  fun i j μ => if j < f μ then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) : ℕ) : ℝ≥0) else 0

def w687120 (r k : ℕ) {m : ℕ} (a : w228079 m) : w228079 r :=
  fun i j μ => if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m then a ⟨(i : ℕ) - k, by omega⟩ j μ else 0

def w208470 (r k : ℕ) (f : ℝ → ℕ) : w228079 r :=
  fun i j μ => (Finset.range (k + 1)).sup fun k' => w687120 r k' (w313887 r (r - k') k' f) i j μ

def v121055 (r k m : ℕ) {R : Type*} [CommRing R] (Z : Fin (r + 1) → R) : Fin (m + 1) → R :=
  fun l => if h : (l : ℕ) + k ≤ r then ((((l : ℕ) + k).choose k : ℕ) : R) * Z ⟨(l : ℕ) + k, by omega⟩ else 0

end w920300.v795985
