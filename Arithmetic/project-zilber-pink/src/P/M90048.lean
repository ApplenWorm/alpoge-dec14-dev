import P.M89331
import P.M77963
import P.M06671
import P.M90307

set_option autoImplicit false
noncomputable section
namespace w399838.w463310.w831747
open Matrix w581521 v999912 Filter Metric v783488.w309628

theorem nz (x : ℤ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem w962180 (x : ℝ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem ev {n : ℕ} (C : ℝ) (e : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ y : w295602 n ℝ, C * (1 + ‖y‖) ^ e ≤ w276988.v132842 b y := by
  filter_upwards [eventually_ge_atTop (e + 1), w962180 C] with b l k y
  refine le_trans ?_ (w276988.w695156 l)
  rw [mul_pow]
  exact mul_le_mul (k.trans (le_self_pow₀ (Nat.one_le_cast.2 (by omega)) e.succ_ne_zero))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) e.le_succ) (by positivity) (by positivity)
theorem v952775 {T j y w : ℝ} (w744651 : 0 ≤ T) (w271445 : 0 ≤ j) (w253539 : 0 ≤ y) (w579066 : 0 ≤ w) (h : w ≤ T * (j + y + w))
    (l : 2 * T * ((1 + j) * (1 + y)) ≤ 1) : w ≤ 1 := by
  have a := mul_nonneg w744651 w271445
  have b := mul_nonneg w744651 w253539
  have c := mul_nonneg a w253539
  linarith [mul_le_mul_of_nonneg_right (show 2 * T ≤ 1 by linarith) w579066]

section
variable {n : ℕ} {L : w148367 n} {J : w295602 n ℝ} (w513829 : J ∈ w715738 L)
include w513829
theorem w136914 : ∃ C : ℝ, 0 < C ∧ ∀ (b : w295602 n ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → (1 + ε) • b ∈ Lie.v142819 L J →
    ∀ y, ε * ‖y‖ ≤ C * ‖y - ad L ℝ b *ᵥ y‖ := by
  obtain ⟨s, s0, hs⟩ := w201113 w513829.2
  obtain ⟨B, w858269, hB⟩ := w747341 (w530770 L J)
  refine ⟨2 * B / s, by positivity, fun b ε e0 e1 h y => ?_⟩
  have w674330 := w860666 w513829 h y
  have w399631 : 0 ≤ w530770 L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (w360990 _ _).symm ▸ w513829.2.posSemidef.dotProduct_mulVec_nonneg _
  have w514551 := (le_abs_self _).trans (hB y (y - ad L ℝ b *ᵥ y))
  have w532452 : s * ‖y‖ ^ 2 ≤ w530770 L J y y := (w360990 y y).symm ▸ hs y
  simp only [v783488.w309628.w758509, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    w568550 w513829 (ad L ℝ b *ᵥ y) y] at w674330 w399631 w514551
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * ‖y - ad L ℝ b *ᵥ y‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left w514551 (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left w532452 e0.le,
    mul_le_mul_of_nonneg_left e1 p]
theorem w994276 : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.v142819 L J, ∀ b' ∈ Lie.v142819 L J, C * (1 + ‖Lie.w389865 L J b‖) ^ 2 * ‖b' - b‖ ≤ 1 →
    ‖Lie.w389865 L J b' - Lie.w389865 L J b‖ ≤ 1 := by
  obtain ⟨a, a0, h⟩ := w807418 w513829 w581521.L.w409144
  obtain ⟨C, C0, k⟩ := w136914 w513829
  obtain ⟨A, w160042, hA⟩ := w814752 L
  obtain ⟨δ, d0, d1, w015032⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a := ⟨min 1 a, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨2 * (C * A * (1 + ‖J‖)) / δ, by positivity, fun b m b' m' l => ?_⟩
  have e := v054334 m
  have e' := v054334 m'
  have h := h b m
  generalize Lie.w389865 L J b = y at *
  generalize Lie.w389865 L J b' = y' at *
  have n0 := norm_nonneg y
  have k := k b (δ / (1 + ‖y‖)) (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (h _ (by positivity) (by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right w015032 n0])) (y' - y)
  have q : y' - y - ad L ℝ b *ᵥ (y' - y) = ad L ℝ (b' - b) *ᵥ (J + y + (y' - y)) := by
    rw [show ad L ℝ (b' - b) = ad L ℝ b' - ad L ℝ b from map_sub (w174642.B.w447472 L ℝ) b' b]
    simp only [sub_mulVec, mulVec_add, mulVec_sub]
    linear_combination e' - e
  rw [q, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← le_div_iff₀' d0] at k
  refine v952775 (T := C * A * ‖b' - b‖ * (1 + ‖y‖) / δ) (by positivity) (norm_nonneg J) n0 (norm_nonneg _) (k.trans ?_)
    (le_of_eq_of_le (by ring) l)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hA _ _).trans
    (mul_le_mul_of_nonneg_left norm_add₃_le (by positivity))) C0.le) (by positivity)) d0.le).trans_eq (by ring)
end

theorem w283160 {D : w063846} (c : v783488.w122178 D) : ∀ᶠ b : ℕ in atTop, ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧
    ∀ v ∈ closedBall (c.cd y) (w857491 b ‖y‖)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ 1 := by
  obtain ⟨δ, d0, -, hδ⟩ := w570589 c L.w764984 L.w926741 L.w409144
  obtain ⟨C, C0, hC⟩ := w994276 D.mem
  obtain ⟨R, hR⟩ := c.op.2.2.1.exists_norm_le
  obtain ⟨E, -, hE⟩ := (LinearMap.toContinuousLinearMap (v783488.w851393.w567187 D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ)).bound
  filter_upwards [ev (n := D.n) (2 / δ) 1, ev (n := D.n) (C * E) 2, w962180 R] with b h1 h2 h3 y m
  obtain ⟨m1, w066881, -⟩ := c.bij.2 y m
  refine ⟨(hR _ m1).trans h3, fun v k => ?_⟩
  have r : w276988.v132842 b y * ‖v - c.cd y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 k) w276988.w338283.le).trans_eq (mul_inv_cancel₀ w276988.w338283.ne')
  have o : v ∈ c.Ω := hδ _ m1 (by
    have := (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)).trans r
    rw [pow_one, mul_assoc, div_mul_eq_mul_div, div_le_one d0] at this
    rw [mem_ball_iff_norm, w066881, lt_div_iff₀ (by positivity)]
    linarith)
  have u := v407895 c L.w764984 L.w926741 m1
  have u' := v407895 c L.w764984 L.w926741 o
  have := hC _ u.1 _ u'.1
  rw [← u.2, ← u'.2, w066881, ← map_sub, ← mulVec_sub] at this
  exact ⟨o, this ((mul_le_mul_of_nonneg_left (hE (v - c.cd y)) (by positivity)).trans (le_of_eq_of_le (by ring)
    ((mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _)).trans r)))⟩
theorem w143865 {D : w063846} {y : w295602 D.n ℝ} (h : y ∈ D.X) (e : w295602 D.n ℂ) : 0 ≤ v565840 D y e :=
  have q : ∀ x, 0 ≤ x ⬝ᵥ D.w569409 y *ᵥ x := (w964983.P.v749107 h).2.posSemidef.dotProduct_mulVec_nonneg
  (add_nonneg (q fun i => (e i).re) (q fun i => (e i).im)).trans_eq (by
    simp [v565840, dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib])

theorem w823485 (c2 : w240050.w599659) (tr : w925875) (w457948 : w670544) : w889083 := fun D => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨c, h⟩ := w399875.w497977.w151179 D
  obtain ⟨e, Ψ, e1, e2, w694113, w033666⟩ := w457948 D
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 65536, eventually_ge_atTop D.n, eventually_ge_atTop c, w962180 ‖D.y₀‖, w283160 K.tow122178,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => nz |D.L.c i j k|,
    eventually_all.2 fun i => eventually_all.2 fun p => (w962180 ‖K.A p i‖).and (w962180 ‖K.B i p‖),
    eventually_all.2 fun i => eventually_all.2 fun j => (w962180 ‖e i j‖).and (w962180 ‖Ψ i j‖)] with b l1 w079641 w166225 w285968 w924829 w568345 w180261 w412565
  refine ⟨⟨⟨l1, w079641, w568345⟩, fun β z ρ m a t u => w399875.w497977.w318824 (m (mem_ball_self (pos_of_mem_ball u))) (m u) (pow_le_pow_right₀
    ((one_le_div (sub_pos.2 (mem_ball_iff_norm.1 u))).2 (sub_le_self _ (norm_nonneg _))) w166225) (h β z ρ m a t u), fun y m y₁ m₁ v =>
      (tr D y m y₁ m₁ v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l1) (w143865 m _))⟩, ⟨w285968, w180261⟩, w924829, e, Ψ, e1, e2, w694113, w033666, w412565⟩

end w399838.w463310.w831747
