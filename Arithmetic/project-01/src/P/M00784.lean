import P.M84160
import P.M09089

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888
open w357961.w080701 (w630197)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def w740474 : G.w536022 dep → G.w536022 dep → v608917 p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : w630197 p} {n : ℕ}

def w825501 (ξ : w672285 W n) (E : G.w536022 dep → w131897 → ZMod (p ^ n)) (z : ι → v608917 p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  w130487 ξ E (w740474 dep p) 1 ⟨z, w344779 (v834982 dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def w225514 (n k : ℕ) (s : w816080) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (ζ : w745122 W n) (ξ : w672285 W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (w : G.w536022 dep → A → v608917 p) {V : Type}
    (y : V → ι → v608917 p), w565755 ζ ξ (σ ^ 2) l → w369767 (fun ω α => Z α ω) → w012146 (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ w640548 ξ Z w σ s ∧ ∀ x x' : w689164 (w667447 ι V), x.v783589 (w667447.v364617 k) → x'.v783589 (w667447.v364617 k) →
      w756867 x + w756867 x' ≤ k →
      |w919496.rel (w914613 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (w914613 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        w640548 ξ Z w σ s * w957111 p dep (s.N * σ) y x x'| ≤ 1 / k * w640548 ξ Z w σ s

def w873631 (n k : ℕ) (s : w816080) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (ζ : w745122 W n) (ξ : w672285 W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.w536022 dep → w131897 → ZMod (p ^ n)) {V : Type} (y : V → ι → v608917 p), w565755 ζ ξ (σ ^ 2) l →
    w369767 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ w640548 ξ E (w740474 dep p) σ s ∧ ∀ x x' : w689164 (w667447 ι V), x.v783589 (w667447.v364617 k) →
      x'.v783589 (w667447.v364617 k) → w756867 x + w756867 x' ≤ k →
      |w919496.rel (w914613 ξ E (w740474 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (w914613 ξ E (w740474 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        w640548 ξ E (w740474 dep p) σ s * w957111 p dep (s.N * σ) y x x'| ≤
        1 / k * w640548 ξ E (w740474 dep p) σ s
end Constants

def w847755 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.w497490.o097893 dep : ℝ) + 1) * ε ≤ 1 → E.w497490.w981723 (E.w497490.o097893 dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : w478944, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.v364617 (w957165 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (w790592 (w846893.v973332 dep) P.N)) →
  w225514 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def w854441 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.w497490.o097893 dep : ℝ) + 1) * ε ≤ 1 → E.w497490.w981723 (E.w497490.o097893 dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : w478944, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.v364617 (w957165 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (w790592 (w846893.v973332 dep) P.N)) →
  w873631 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end w439130.w906888.w731238.w893160
