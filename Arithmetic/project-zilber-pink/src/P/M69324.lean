import P.M68241

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix Complex Filter Topology Metric w581521.L
open w581521.N (v298013 w165337)
open w581521.w964983 (w379299 v376252)
variable {D : w063846}

theorem w903076 (a b : ℝ) : ((2 : ℂ)⁻¹ * (I * a - b)).re = -b / 2 := by
  have : (I * a - b : ℂ).re = -b := by simp
  rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp, re_ofReal_mul, this]
  ring
theorem w374647 {R : Type} [Ring R] {g g' A : R} (e : g * g' = 1) (h : A ^ 3 = 0) : (g' * A * g) ^ 3 = 0 :=
  calc _ = g' * A * (g * g') * A * (g * g') * A * g := by simp only [pow_three, mul_assoc]
    _ = g' * A ^ 3 * g := by rw [e]; simp only [pow_three, mul_assoc, one_mul, mul_one]
    _ = 0 := by rw [h, mul_zero, zero_mul]
theorem w596354 : ∃ C : ℝ, 0 < C ∧ ∀ x : w295602 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ C * ‖D.pm D.y₀ *ᵥ v337716 x‖ := by
  obtain ⟨s, s0, hs⟩ := v783488.w309628.w201113 D.mem.2
  obtain ⟨C, C0, hC⟩ := v783488.w309628.w747341 (toBilin' (w825663 D.L ℝ))
  refine ⟨4 * C / s, by positivity, fun x h => ?_⟩
  have w450000 : x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 := by
    rw [w891079]
    exact (isNilpotent_trace_of_isNilpotent ⟨2, by rw [← sq, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h, zero_mul]⟩).eq_zero
  have w456038 := hs x
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq (ad D.L ℝ D.y₀), ← mulVec_mulVec, mulVec_add, mulVec_smul,
    dotProduct_neg, dotProduct_add, dotProduct_smul, w450000, smul_eq_mul] at w456038
  have w475049 : ‖ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x‖ ≤ 2 * ‖D.pm D.y₀ *ᵥ v337716 x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have e : ((D.pm D.y₀ *ᵥ v337716 x) i).re = -(ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x) i / 2 := by
      rw [v783488.w851393.w243478, w427907, w427907]; exact w903076 _ _
    have := (abs_re_le_norm ((D.pm D.y₀ *ᵥ v337716 x) i)).trans (norm_le_pi_norm _ i)
    rw [e, abs_div, abs_neg, abs_two] at this
    rw [Real.norm_eq_abs]
    linarith
  have b := hC x (ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x)
  rw [toBilin'_apply', Real.norm_eq_abs] at b
  rcases (norm_nonneg x).eq_or_lt with z | z
  · rw [← z]; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ z
  linarith only [w456038, b, neg_abs_le (x ⬝ᵥ w825663 D.L ℝ *ᵥ ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x),
    mul_le_mul_of_nonneg_left w475049 (mul_pos C0 z).le]
theorem w103532 (γ : w473129 D.n) {v : w295602 D.n ℤ} (h : v ≠ 0) : ∃ i, 1 ≤ |(w656176 ℝ γ *ᵥ fun i => (v i : ℝ)) i| := by
  have n : γ.1 *ᵥ v ≠ 0 := fun z => h (by
    have := congrArg (γ⁻¹.1 *ᵥ ·) z
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n
  refine ⟨i, le_of_le_of_eq ?_ (congrArg abs ((Int.castRingHom ℝ).map_mulVec γ.1 v i))⟩
  rw [eq_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi
theorem w741118 (a : D.w498032) : ∃ B : ℝ, 0 ≤ B ∧ ∀ K : ℝ, 1 ≤ K → ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ K) → ∀ x ∈ a.K, ∀ y,
    D.w062698 (a.w366591 fun j => I * t j) x y → ‖y‖ ≤ B * K := by
  obtain ⟨B, hB⟩ := a.w236842
  refine ⟨|B| + ∑ j, ‖fun i => (a.N j i : ℝ)‖, by positivity, fun K K1 t ht x hx y h => ?_⟩
  have e := norm_sub_le (y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) (∑ j, (t j / 2) • fun i => (a.N j i : ℝ))
  rw [add_sub_cancel_right] at e
  rw [add_mul, Finset.sum_mul]
  refine e.trans (add_le_add ((hB t (fun j => (ht j).1) x hx y h).trans ((le_abs_self B).trans
    (le_mul_of_one_le_right (abs_nonneg B) K1))) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [norm_smul, Real.norm_of_nonneg (by linarith [(ht j).1]), mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [(ht j).1, (ht j).2]) (norm_nonneg _)

end w581521.Z.w384949
