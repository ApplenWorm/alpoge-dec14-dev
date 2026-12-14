module

public import P.M90239

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w693700
variable {R : w913560} {S : v232698 R}

theorem w455542 {n X m w344057 k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * w344057 * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * w344057 * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * w344057 * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * w344057 * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem w039349 {v : S.w537143} (h : v.v602443) (x z z' : S.X) :
    v.w427330 x (v.ν z) - v.w427330 x (v.ν z') ≤ w225675 x * dist z z' := by
  have zero : ∀ p, v.w427330 0 p = 0 := fun p => by simpa [w593988.zero_smul'] using h.w110835 0 x p
  have := h.w200129 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.w623901 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem v791119 (hn : 0 < R.n) {𝔭 : v921748} (w713276 : α ≠ γ) (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w233979 : 𝔭.v364617 R)
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ w982633, R.v322820 (𝔭.v489398 (Z α) (Z γ)) w982633)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let w344057 := dist z₀ (S.v311397 a z₀)
    let m := v296260 R.n S.κ (fun j => w (α, j)) - v296260 R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w) ≤ w344057 + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (w225675 z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * w344057 * w225675 z₀) ≤
        𝔭.depth R * (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν z₀) := by
  intro z₀ w344057 m
  obtain ⟨F⟩ := S.w466472 w512847 w713276 hz w (w877747 k) a
  rw [w326862] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, w305471⟩ := S.w467366 hn F w512847 w713276 k.succ_pos (w877747 k) hw 𝔭.v490912 (den 𝔭)
    (w202302 w233979).1 (w202302 w233979).2 (w421834 w233979 k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (w019688 w233979).2
  have w727006 := S.w727006 w233979
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast w305471, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (w464335 F w233979 hy e) pos.le
  have w098123 := mul_le_mul_of_nonneg_left (w455542 k.cast_nonneg lower) depth
  have move : (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν (S.v311397 a z₀)) / (k + 1) ≤
      (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν z₀) / (k + 1) + w344057 * w225675 z₀ := by
    have w994276 := w039349 w727006 x (S.v311397 a z₀) z₀
    rw [dist_comm] at w994276
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ w344057)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have w632427 := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * w225675 x ^ 2 - k * (𝔭.depth R * w225675 z₀ * w225675 x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((w225675 x ^ 2 - k * (w225675 z₀ * w225675 x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.w179796, w727006.w110835]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end w357961.w075803.w693700
