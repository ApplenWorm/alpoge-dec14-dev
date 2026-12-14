module
public import P.M90239

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w693700
variable {R : w913560} {S : v232698 R}

theorem w455542 {n X m w344057 k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * w344057 * n ≤ X *
    n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * w344057 * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have hK : 0 < k + 1 := by linarith
  rw [le_div_iff₀ hK, sub_mul, sub_mul, add_mul, div_mul_cancel₀ m hK.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ k + 2), sq_nonneg ((k + 1) * n -
      X)]

theorem w039349 {v : S.w537143} (h : v.v602443) (x z z' : S.X) :
    v.w427330 x (v.ν z) - v.w427330 x (v.ν z') ≤ w225675 x * dist z z' := by
  have zero : ∀ p, v.w427330 0 p = 0 := fun p => by
    simpa [w593988.zero_smul'] using h.w110835 0 x p
  have w994276 := h.w200129 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at w994276
  exact w994276.trans (mul_le_mul_of_nonneg_left (h.w623901 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ →
    ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem v791119 (hn : 0 < R.n) {𝔭 : v921748} (w713276 : α ≠ γ) (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w233979 : 𝔭.v364617 R)
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ w982633,
        R.v322820 (𝔭.v489398 (Z α) (Z γ)) w982633)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let w344057 := dist z₀ (S.v311397 a z₀)
    let m := v296260 R.n S.κ (fun j => w (α, j)) - v296260 R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w) ≤ w344057 + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (w225675 z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * w344057 *
          w225675 z₀) ≤
        𝔭.depth R * (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν z₀) := by
  dsimp only
  obtain ⟨F⟩ := S.w466472 w512847 w713276 hz w (w877747 k) a
  have hL' : ∃ w982633, R.v322820 (den 𝔭 • Z α + 𝔭.v490912 • Z γ) w982633 := by simpa only [w326862] using hL
  obtain ⟨x, y, rep, fibre, lower, upper, w305471⟩ :=
      S.w467366 hn F w512847 w713276 k.succ_pos (w877747 k) hw
    𝔭.v490912 (den 𝔭) (w202302 w233979).1 (w202302 w233979).2 (w421834 w233979 k) hL'
  have node := w464335 F w233979 rep fibre
  have w994276 := w039349 (S.w727006 w233979) x (S.v311397 a (S.K Z w)) (S.K Z w)
  rw [dist_comm] at w994276
  have hd : 0 ≤ 𝔭.depth R := (w019688 w233979).2
  push_cast at lower upper
  have w098123 := mul_le_mul_of_nonneg_left (w455542 (Nat.cast_nonneg k) lower) hd
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by rw [w326862]; simpa only [Nat.cast_add,
      Nat.cast_one] using w305471, ?_⟩
  rw [S.w179796, (S.w727006 w233979).w110835]
  push_cast
  simp only [div_eq_mul_inv] at w098123 ⊢
  have w155310 : (0 : ℝ) < k + 1 := by positivity
  set c : ℝ := ((k : ℝ) + 1)⁻¹
  have c0 : 0 ≤ c := inv_nonneg.2 w155310.le
  have one : ∀ t : ℝ, c * ((k + 1) * t) = t := fun t => by
    rw [← mul_assoc, inv_mul_cancel₀ w155310.ne', one_mul]
  have short : c * (w225675 x * dist (S.K Z w) (S.v311397 a (S.K Z w))) ≤ w225675 (S.K Z w) *
      dist (S.K Z w) (S.v311397 a (S.K Z w)) := by
    calc _ ≤ c * ((k + 1) * (w225675 (S.K Z w) * dist (S.K Z w) (S.v311397 a (S.K Z w)))) := by
          exact mul_le_mul_of_nonneg_left
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right upper dist_nonneg) c0
      _ = _ := one _
  have e := one (S.D (S.K Z w))
  linarith [mul_le_mul_of_nonneg_left node c0, mul_le_mul_of_nonneg_left w994276 (mul_nonneg hd c0),
    mul_le_mul_of_nonneg_left short hd]

end w357961.w075803.w693700
