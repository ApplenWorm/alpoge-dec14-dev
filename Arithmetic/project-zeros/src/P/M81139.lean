module

public import P.M62985

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

def w763058 (κ : ℝ) (b w669257 : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊(x / κ + w669257 + θ) / b⌋

theorem w337972 {κ : ℝ} (hκ : 0 < κ) (b w669257 : ℕ) (θ : ℝ) : w560912.w143928 (w763058 κ b w669257 θ) := by
  refine ⟨fun x y hxy => ?_, ⟨1 / κ + w669257 + |θ| + b, fun x => ?_⟩⟩
  · unfold w763058
    gcongr
  · unfold w763058
    set y : ℝ := x / κ + w669257 + θ with hy
    have key : |(b : ℝ) * ⌊y / b⌋| ≤ |y| + b := by
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · simp [h0]
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
        have h1 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
          have := Int.floor_le (y / b)
          calc (b : ℝ) * ⌊y / b⌋ ≤ b * (y / b) := by gcongr
            _ = y := by field_simp
        have h2 : y - b < (b : ℝ) * ⌊y / b⌋ := by
          have := Int.lt_floor_add_one (y / b)
          calc y - b = b * (y / b - 1) := by field_simp
            _ < b * ⌊y / b⌋ := by gcongr; linarith
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have hyb : |y| ≤ |x| / κ + w669257 + |θ| := by
      have h3 : |x / κ| = |x| / κ := by rw [abs_div, abs_of_pos hκ]
      calc |y| ≤ |x / κ + w669257| + |θ| := abs_add_le _ _
        _ ≤ |x / κ| + |(w669257 : ℝ)| + |θ| := by gcongr; exact abs_add_le _ _
        _ = |x| / κ + w669257 + |θ| := by rw [h3, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w669257)]
    have h4 : 0 ≤ ((w669257 : ℝ) + |θ| + b) * |x| := by positivity
    have h5 : |x| / κ = 1 / κ * |x| := by ring
    have w911673 : 0 ≤ 1 / κ := by positivity
    nlinarith [abs_nonneg x]

def w596062 (c : w569116 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b w669257 : ℕ) (θ : ℝ)
    (q : ℕ) : w560912 (M.Sub (Fin q)) :=
  w560912.comp (w763058 κ b w669257 θ) (w337972 hκ b w669257 θ) (c.w324956 g hg q)

def v387518 (c : w569116 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b w669257 : ℕ) (θ : ℝ)
    (q : ℕ) : w560912 (M.Sub (Fin q)) :=
  w459726 (0 : M.F) q ⊞₂ w596062 c g hg hκ b w669257 θ q

end w920300.w403676.v774328
