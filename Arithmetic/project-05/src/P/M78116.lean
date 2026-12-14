module
public import P.M93393

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162

def w395812 (H : ℝ) : ℕ := ⌈Real.exp H⌉₊

def w427551 (H : ℝ) (W : ℕ) : ℕ := ⌊Real.exp (H / W)⌋₊ + 1

theorem w160652 {y : ℝ} (hy : 0 < y) (h : Real.log y ≤ 0) : y ≤ 1 := by
  rw [← Real.exp_log hy]; exact Real.exp_le_one_iff.mpr h

theorem w472452 {t : ℝ} (ht : 0 ≤ t) : Real.exp t + 1 ≤ Real.exp (t + 1) := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_add]; nlinarith

theorem w497259 {H : ℝ} (hH : 0 ≤ H) :
    1 ≤ w395812 H ∧ Real.exp H ≤ w395812 H ∧ Real.log (w395812 H) ≤ H + 1 := by
  have h1 : 1 ≤ Real.exp H := Real.one_le_exp hH
  have hle : Real.exp H ≤ w395812 H := Nat.le_ceil _
  have hlt : (w395812 H : ℝ) < Real.exp H + 1 := Nat.ceil_lt_add_one (Real.exp_pos H).le
  have hpos : (0 : ℝ) < w395812 H := by linarith
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ w395812 H), hle, ?_⟩
  rw [Real.log_le_iff_le_exp hpos]
  linarith [w472452 hH]

theorem w095016 {H : ℝ} {W : ℕ} (hH : 0 ≤ H) (hW : 0 < W) :
    2 ≤ w427551 H W ∧ H / W < Real.log (w427551 H W) ∧ Real.log (w427551 H W) ≤ H / W + 1 := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have ht : 0 ≤ H / W := div_nonneg hH hW'.le
  have h1 : 1 ≤ Real.exp (H / W) := Real.one_le_exp ht
  have hfl : 1 ≤ ⌊Real.exp (H / W)⌋₊ := Nat.le_floor (by simpa using h1)
  have hlt : Real.exp (H / W) < w427551 H W := by
    unfold w427551; push_cast; exact Nat.lt_floor_add_one _
  have hle : (w427551 H W : ℝ) ≤ Real.exp (H / W) + 1 := by
    unfold w427551; push_cast; linarith [Nat.floor_le (Real.exp_pos (H / W)).le]
  have hpos : (0 : ℝ) < w427551 H W := by linarith
  refine ⟨by unfold w427551; omega, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt hpos]; exact hlt
  · rw [Real.log_le_iff_le_exp hpos]; linarith [w472452 ht]

theorem w518925 {N : ℕ} (hN : 1 ≤ N) :
    Height.logHeight₁ ((N : ℚ)⁻¹) = Real.log N := by
  rw [Height.logHeight₁_inv, Rat.logHeight₁_eq_log_max]
  simp [max_eq_left hN]

theorem w601434 {L : Type} [Field L] (τ : L →+* ℂ) (N : ℕ) :
    ‖τ (((N : ℚ)⁻¹ : ℚ) : L)‖ = (N : ℝ)⁻¹ := by
  rw [map_ratCast]; simp

theorem w719921 {L : Type} [Field L] (τ : L →+* ℂ) {H : ℝ} {x y : L} (hxy : x * y = 1)
    (hx : ‖τ x‖ ≤ Real.exp H) (hy : ‖τ y‖ ≤ Real.exp H) :
    0 < ‖τ x‖ ∧ ‖τ y‖ = ‖τ x‖⁻¹ ∧ Real.log ‖τ x‖ ≤ H ∧ -Real.log ‖τ x‖ ≤ H := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hpos : 0 < ‖τ x‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hx0)
  have w728137 : ‖τ x‖ * ‖τ y‖ = 1 := by rw [← norm_mul, ← map_mul, hxy, map_one, norm_one]
  have hinv : ‖τ y‖ = ‖τ x‖⁻¹ := eq_inv_of_mul_eq_one_right w728137
  refine ⟨hpos, hinv, (Real.log_le_iff_le_exp hpos).mpr hx, ?_⟩
  rw [← Real.log_inv, ← hinv]
  exact (Real.log_le_iff_le_exp (by rw [hinv]; positivity)).mpr hy

theorem w950418 : w281920 := by
  intro hR Φ s W D₀ l L _ _ x inv ξ φ τ H hW hH hx
  obtain ⟨hN1, w425738, w448075⟩ := w497259 hH
  obtain ⟨hM2, w221135, w625586⟩ := w095016 hH hW
  have w128625 : (0 : ℝ) < w395812 H := by exact_mod_cast (by omega : 0 < w395812 H)
  have w931902 : (0 : ℝ) < w427551 H W := by exact_mod_cast (by omega : 0 < w427551 H W)
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have w605702 : H < W * Real.log (w427551 H W) := by
    have := (div_lt_iff₀ hWr).mp w221135; linarith
  have w520568 : H / W ≤ H := div_le_self hH (by exact_mod_cast hW)
  have hb := fun a => w719921 τ (hx a).1 (hx a).2 (hx (inv a)).2
  choose e he using fun i => hR (-Real.log ‖τ (x (ξ i))‖) (Real.log (w427551 H W)) H W hW
    (abs_le.mpr ⟨by linarith [(hb (ξ i)).2.2.1], by linarith [(hb (ξ i)).2.2.2]⟩) w605702
  have key : ∀ (k : ℤ) (z : L), ‖τ ((((w427551 H W : ℚ)⁻¹ : ℚ) : L) ^ k * z)‖ =
      ((w427551 H W : ℝ)⁻¹) ^ k * ‖τ z‖ := by
    intro k z; rw [map_mul, map_zpow₀, norm_mul, norm_zpow, w601434]
  have w982408 : ∀ (k : ℤ) (t : ℝ), 0 < t →
      Real.log (((w427551 H W : ℝ)⁻¹) ^ k * t) = -(k * Real.log (w427551 H W)) + Real.log t := by
    intro k t ht
    rw [Real.log_mul (by positivity) ht.ne', Real.log_zpow, Real.log_inv]; ring
  refine ⟨(w427551 H W : ℚ)⁻¹, (w395812 H : ℚ)⁻¹, e, by positivity, by positivity, ?_, ?_,
    fun i => (he i).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w518925 (by omega)]; linarith
  · rw [w518925 hN1]; linarith
  · intro a
    rw [map_mul, norm_mul, w601434, inv_mul_le_iff₀ w128625, mul_one]
    exact (hx a).2.trans w425738
  · rw [w601434]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
  · rw [w601434]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ w427551 H W))
  · intro i
    obtain ⟨hpos, hinv, -, -⟩ := hb (ξ i)
    obtain ⟨-, h1, h2⟩ := he i
    constructor
    · rw [key]
      apply w160652 (by rw [hinv]; positivity)
      rw [w982408 _ _ (by rw [hinv]; positivity), hinv, Real.log_inv]
      push_cast; linarith
    · rw [mul_comm, key]
      apply w160652 (by positivity)
      rw [w982408 _ _ hpos]
      push_cast; linarith
  · obtain ⟨hpos, -, -, -⟩ := hb φ
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, norm_div, norm_mul, norm_pow, norm_pow, norm_pow,
      w601434, w601434,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]
    have h1 : (D₀ : ℝ) * Real.log (w395812 H) ≤ D₀ * (H + 1) :=
      mul_le_mul_of_nonneg_left w448075 (Nat.cast_nonneg _)
    have h2 : (W : ℝ) * Real.log (w427551 H W) ≤ H + W := by
      have := mul_le_mul_of_nonneg_left w625586 hWr.le
      rwa [mul_add, mul_div_cancel₀ _ hWr.ne', mul_one] at this
    linarith

end w439130.w966260.w738162
