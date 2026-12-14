module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section
namespace w439130.w979832.w424628
open UnitAddTorus MeasureTheory

def w113133 (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ n ∈ I, a n * mFourier ![n, n ^ 3] t

def w283574 (I : Finset ℤ) (s c : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 4 => I).filter fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c).card

def w761888 (I : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2

def w105748 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ s c : ℤ,
  (w283574 (Finset.Icc (N : ℤ) (2 * N)) s c : ℝ) ≤ C ε * (N : ℝ) ^ ε

def w227419 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ s : ℕ, 1 ≤ s → ∀ m : ℤ,
  ({p : ℤ × ℤ × ℤ | 3 * |p.1| ≤ s ∧ 3 * |p.2.1| ≤ s ∧ 3 * |p.2.2| ≤ s ∧
    s * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) + 2 * p.1 * p.2.1 * p.2.2 = m}.ncard : ℝ) ≤ C ε * (s : ℝ) ^ ε

def w333784 (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ a : ℤ → ℂ,
  ∫ t, ‖w113133 (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8 ≤
    K ε * (N : ℝ) ^ ε * w761888 (Finset.Icc (-(N : ℤ)) N) a ^ 4

def w557967 : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ) (R : ℝ), (∀ s c, (w283574 I s c : ℝ) ≤ R) →
  ∫ t, ‖w113133 I a t‖ ^ 8 ≤ R * w761888 I a ^ 4

def w636504 : Prop := ∀ (J : ℕ) (I : Finset ℤ) (P : Fin J → Finset ℤ) (a : ℤ → ℂ),
  (∀ j k, j ≠ k → Disjoint (P j) (P k)) → (∀ j, P j ⊆ I) → (∀ n ∈ I, ∃ j, n ∈ P j) →
    ∫ t, ‖w113133 I a t‖ ^ 8 ≤ (J : ℝ) ^ 7 * ∑ j, ∫ t, ‖w113133 (P j) a t‖ ^ 8

def v223217 : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ),
  ∫ t, ‖w113133 (I.image fun n => -n) a t‖ ^ 8 = ∫ t, ‖w113133 I (fun n => a (-n)) t‖ ^ 8

def w624839 : Prop := ∀ (I I' : Finset ℤ) (s c : ℤ), I ⊆ I' → w283574 I s c ≤ w283574 I' s c

def w193785 : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
  (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ^ 7 ≤ (14 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ ε

def w514624 : Prop := ∀ C : ℝ → ℝ, w105748 C →
  w333784 fun ε => (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0

def w806029 : Prop := ∀ (N : ℕ) (x : Fin 4 → ℤ), (∀ i, x i ∈ Finset.Icc (N : ℤ) (2 * N)) →
  3 * |x 0 + x 1 - x 2 - x 3| ≤ ∑ i, x i ∧ 3 * |x 0 - x 1 + x 2 - x 3| ≤ ∑ i, x i ∧
    3 * |x 0 - x 1 - x 2 + x 3| ≤ ∑ i, x i ∧
    3 * ((∑ i, x i) * ((x 0 + x 1 - x 2 - x 3) ^ 2 + (x 0 - x 1 + x 2 - x 3) ^ 2 + (x 0 - x 1 - x 2 + x 3) ^ 2) +
      2 * (x 0 + x 1 - x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 - x 2 + x 3)) =
      16 * ∑ i, x i ^ 3 - (∑ i, x i) ^ 3

def w032920 : Prop := ∀ C : ℝ → ℝ, w227419 C →
  w105748 fun ε => max (C ε) 0 * 8 ^ ε

end w439130.w979832.w424628
