import P.M05769

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

def w641170 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ),
    w970193 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix Bool A (v608917 p)) (j : Fin n) (N N' s : v608917 p), w369767 (fun ω α => Z α ω) → w012146 w →
      IsUnit (N - N') →
      ξ Z (w019550 N w) (w685963 j) ⊞₂ ξ Z (w019550 N' w) (w685963 j) = ξ Z (w019550 s w) (w176423 j)

def w204108 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ),
    w970193 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix Bool A (v608917 p)) (j : Fin n), w369767 (fun ω α => Z α ω) → w012146 w →
      w225675 (ξ Z w (w685963 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      w530770 (ξ Z w (w685963 j)) (ξ Z w (w176423 j)) = 2 * w225675 (ξ Z w (w685963 j)) ^ 2 - κ ∧
      w530770 (ξ Z w (w176423 j)) (ξ Z w (w176423 j)) + 4 * w225675 (ξ Z w (w685963 j)) ^ 2 -
        4 * w530770 (ξ Z w (w685963 j)) (ξ Z w (w176423 j)) = 2 * κ

def w098811 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * w225675 z ^ 2 - κ ≤ w530770 h z → dist h V ≤ c * w225675 z → w530770 z V = 2 * w225675 z ^ 2 - κ →
    w530770 V V + 4 * w225675 z ^ 2 - 4 * w530770 z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def w105103 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ),
    w970193 ζ ξ κ → w369569 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix Bool A (v608917 p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : v608917 p),
      w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : v608917 p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * w225675 (ξ Z (w019550 s w) (w685963 j)) ^ 2 - κ ≤
        w530770 (v568159 p (fun v => w910115 (N v : ZMod p)) (fun v => c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j))
          (w356867 s)) (ξ Z (w019550 s w) (w685963 j))

def w910544 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : v608917 p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k, w225675 (u v.succ.succ)

def w524236 : Prop := w641170 → w204108 → w098811 → w105103 → w910544 → w345014

end w439130.w906888.w565755.w569116
