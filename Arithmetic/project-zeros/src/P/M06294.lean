module

public import P.M81139

@[expose] public section

noncomputable section

namespace w920300.w403676.w062624

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

def w803127 (κ : ℝ) (b w669257 : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b⌋

theorem w443719 (κ : ℝ) (b w669257 : ℕ) (θ x : ℝ) : 0 ≤ w803127 κ b w669257 θ x := by
  unfold w803127
  have w573381 : 0 ≤ min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) := le_min (le_max_right _ _) (by positivity)
  have hf : (0 : ℤ) ≤ ⌊min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b⌋ :=
    Int.floor_nonneg.2 (div_nonneg w573381 (Nat.cast_nonneg _))
  have hf' : (0 : ℝ) ≤ (⌊min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b⌋ : ℝ) := by exact_mod_cast hf
  exact mul_nonneg (Nat.cast_nonneg _) hf'

theorem w316777 (κ : ℝ) (b w669257 : ℕ) (θ x : ℝ) : w803127 κ b w669257 θ x ≤ 2 * (w669257 : ℝ) := by
  unfold w803127
  have hv1 : min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) ≤ 2 * (w669257 : ℝ) := min_le_right _ _
  rcases Nat.eq_zero_or_pos b with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
    have hfl := Int.floor_le (min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b)
    calc (b : ℝ) * ⌊min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b⌋
        ≤ b * (min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b) := by gcongr
      _ = min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) := by field_simp
      _ ≤ 2 * (w669257 : ℝ) := hv1

theorem w596653 {κ : ℝ} (hκ : 0 < κ) (b w669257 : ℕ) (θ : ℝ) : w560912.w143928 (w803127 κ b w669257 θ) := by
  refine ⟨fun x y hxy => ?_, ⟨2 * (w669257 : ℝ), fun x => ?_⟩⟩
  · have h1 : x / κ + w669257 + θ ≤ y / κ + w669257 + θ := by gcongr
    have h2 : min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) ≤ min (max (y / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) :=
      min_le_min_right _ (max_le_max_right _ h1)
    have h3 : min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b ≤
        min (max (y / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg           _)
    have h4 := Int.floor_mono h3
    have h5 : (⌊min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b⌋ : ℝ) ≤
        (⌊min (max (y / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b⌋ : ℝ) := by exact_mod_cast h4
    unfold w803127
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg        _)
  · rw [abs_of_nonneg (w443719 κ b w669257 θ x)]
    have w911673 := w316777 κ b w669257 θ x
    have h7 : (0 : ℝ) ≤ 2 * (w669257 : ℝ) * |x| := by positivity
    nlinarith

def w242690 (c : w569116 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b w669257 : ℕ) (θ : ℝ)
    (q : ℕ) : w560912 (M.Sub (Fin q)) :=
  w560912.comp (w803127 κ b w669257 θ) (w596653 hκ b w669257 θ) (c.w324956 g hg q)

def w043825 (c : w569116 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b w669257 : ℕ) (θ : ℝ)
    (q : ℕ) : w560912 (M.Sub (Fin q)) :=
  w459726 (0 : M.F) q ⊞₂ w242690 c g hg hκ b w669257 θ q

end w920300.w403676.w062624
