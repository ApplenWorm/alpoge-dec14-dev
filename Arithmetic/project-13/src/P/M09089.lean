import P.M62012
import P.M44363
import P.M60705

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w497490
open w357961 w357961.w075803
open w357961.w560388 (w689164 w816080)

def w768557 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : w816080) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (σ : ℝ)
    (E : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    w560388.v307400 ζ (σ ^ 2) → w080701.w369767 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.w845683 s ζ E σ ∧ ∀ x x' : w689164 (w667447 ι V), x.v783589 (w667447.v364617 k) → x'.v783589 (w667447.v364617 k) →
      w560388.w779380.w756867 x + w560388.w779380.w756867 x' ≤ k →
      |w919496.rel (G.w634623 s ζ E σ y x) (G.w634623 s ζ E σ y x') - G.w845683 s ζ E σ * w726233 p dep (s.N * σ) y x x'| ≤
        1 / k * G.w845683 s ζ E σ

def w582479 : Prop := G.w018541 → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → w285061 dep C 1 → ε ≤ 1 → 100 * ((o097893 dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : w560388.w779380.w478944, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.v364617 (w560388.w779380.w957165 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (w560388.w779380.w790592 (w560388.w846893.v973332 dep) P.N)) →
  w768557 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def w048216 : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ w981723 b ∧ w981723 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < w791079 b k ∧ w791079 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * w791079 b k ≤ 1 ∧
    w981723 b * k * w791079 b k ≤ 1 / k

def w689155 : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ w378876 b n (w791079 b k) ∧
  1 ≤ (w472919 b n k : ℝ) * (w791079 b k / w378876 b n (w791079 b k)) ∧
  w378876 b n (w791079 b k) ≤ w472919 b n k ∧
  1 ≤ (w472919 b n k : ℝ) * (w224414 b n (w791079 b k) / 2) ∧
  max (w784673 b n (w791079 b k)) (w177794 b n (w791079 b k)) ≤ w472919 b n k
def w737995 : Prop := w048216 → w689155

def w373782 : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → w472919 b n k ≤ w472919 b' n' k'
def w406575 : Prop := Computable w780137

end w439130.E.w497490
