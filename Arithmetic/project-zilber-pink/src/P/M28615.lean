import P.M77963
import P.M16443
import P.M29272
import P.M26085
import P.M68241

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w700015
open w581521 w581521.w063846 Matrix Complex Metric K Function
open w964983.Y (w038680 w354353)
open w810138 (ex)
variable {D : w063846} {R b c j k m : ℕ} {F : ℕ → ℕ} {t : Fin m → ℝ}

instance w175938 {g : w265480 F} {B : w524132 R} : w219439 (w601798 g B) (F^[j] R) j := ⟨le_rfl⟩
theorem o153732 (g : w265480 F) (s : w224615 D R) {t : ℕ} (k : ℕ) {j : ℕ} [h : w219439 (w601798 g s.1) t j] (l : j ≤ k := by decide) : t ≤ F^[k] R :=
  o097893 (w601798 g s.1) t k l
section
variable {E : Type} [SeminormedAddGroup E] {y : E}
theorem w701821 : v132842 b y ≤ Real.exp (b * b * (1 + ‖y‖)) := by
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b * (1 + ‖y‖))]) b
theorem w085991 (h : 1 ≤ b) : v132842 b y ≤ ((2 * b * b) ^ b : ℕ) * Real.exp ((1 + ‖y‖) / 2) := by
  have : (0 : ℝ) < b := Nat.cast_pos.2 h
  rw [show (1 + ‖y‖) / 2 = b * ((1 + ‖y‖) / (2 * b)) by field_simp, Real.exp_nat_mul, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))) b
  push_cast
  field_simp
end
theorem w663682 {p q : ℕ} (h : 0 < q) (a : p ≤ R) (a' : q ≤ R) : w123946 R ((p : ℚ) / q) := by
  refine ⟨Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (-p : ℤ), fun e => ?_, Polynomial.natDegree_linear_le.trans (by omega), fun i => ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) e
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    simp [mul_div_cancel₀, this]

def w555943 (z : Fin m → ℂ) (j : Fin m) : ℂ := ex (z j / 6)
theorem w290548 (z : Fin m → ℂ) (j : Fin m) : ‖w555943 z j‖ = Real.exp (-(Real.pi / 3 * (z j).im)) := by
  rw [w555943, ex, norm_exp]
  simp
  ring
theorem w695880 {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) : w555943 z ∈ closedBall (0 : Fin m → ℂ) (1 + 1 / b) :=
  mem_closedBall_zero_iff.2 (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (w290548 z j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := h j; positivity)))).trans (le_add_of_nonneg_right (by positivity)))
theorem w871580 (t : Fin m → ℝ) : ‖fun j => I * t j‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by simpa using norm_le_pi_norm t j
theorem w094688 {A W : ℝ} (t0 : ∀ j, 0 ≤ t j) (h0 : A ≤ W) (h : ∀ j, A ≤ W * Real.exp (-t j)) : A ≤ W * Real.exp (-‖t‖) := by
  cases isEmpty_or_nonempty (Fin m)
  · simpa [Subsingleton.elim t 0] using h0
  · obtain ⟨j, u⟩ := Finite.exists_max t
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (u i))
      ((le_abs_self _).trans (norm_le_pi_norm t j)) ▸ h j
theorem w399938 {a : D.w498032} (n : w915899 R b a) {x} (hx : x ∈ a.K) {z : Fin a.m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ≤ v132842 b z ∧ 1 ≤ v132842 b z * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ :=
  let ⟨_, _, _, u⟩ := n.tr x hx z fun j => (neg_nonpos.2 (by positivity)).trans (h j); u
theorem w181628 {A u v : ℝ} (h : 1 ≤ u * v) (a : 0 ≤ A) : A ≤ A * v ^ k * u ^ k :=
  (le_mul_of_one_le_right a (one_le_pow₀ h (n := k))).trans_eq (by ring)

theorem w555256 (w109143 : N.w781405) (cn : w964983.w731612) (w541791 : w964983.w383603) {a : D.w498032} (n : w915899 R b a) (w747348 : 1 ≤ b) (l : (b * (1 + 4)) ^ b ≤ c) {x} (hx : x ∈ a.K)
    {f} (h : D.w387038 3 k f) {s : ℝ} (u : ∀ y ∈ w865836 D c, ‖f y‖ ≤ s) : ∃ Θ : (Fin a.m → ℂ) → ℂ, DifferentiableOn ℂ Θ (closedBall 0 (1 + 1 / b)) ∧
      (∀ q ∈ closedBall 0 (1 + 1 / b : ℝ), ‖Θ q‖ ≤ s * c ^ k ∧ (w964983.w854751 D k f → (∃ j, q j = 0) → Θ q = 0)) ∧
      ∀ z y, (∀ j, 0 ≤ (z j).im) → D.w062698 (a.w366591 z) x y → ‖f y‖ = ‖Θ (w555943 z)‖ * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ^ k := by
  have tr := n.tr x hx
  have w305028 : (1 / b : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 w747348) b.cast_nonneg
  have w512593 : (0 : ℝ) ≤ 1 / b := by positivity
  generalize (1 / b : ℝ) = η at *
  obtain ⟨x', t', -⟩ := tr (fun _ => -(I * η)) fun j => by simp
  have X := a.w115587.2 hx
  obtain ⟨η', e0, O, -, o, -, H⟩ := w541791 D 3 a {x'} three_pos isCompact_singleton (Set.singleton_subset_iff.2 t'.1)
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  replace o : D.co D.y₀ x' ∈ O := o ⟨x', rfl, rfl⟩
  obtain ⟨w271445, w093081, -⟩ := (cn D).1 _ (w038680 w109143 a _) x X x' t'
  obtain ⟨ρ, e⟩ : ∃ ρ, ρ = Real.exp (Real.pi / 3 * η) := ⟨_, rfl⟩
  have r : 1 + η ≤ ρ := by nlinarith [Real.add_one_le_exp (Real.pi / 3 * η), Real.pi_gt_three]
  have w575353 : 0 < ρ := by linarith
  have mp : ∀ q ∈ closedBall (0 : Fin a.m → ℂ) ρ, ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η' / (3 : ℕ))) ×ˢ O :=
    fun q m => ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg w575353.le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 m) w575353.le) (Real.one_lt_exp_iff.2 (by positivity))), o⟩
  obtain ⟨T, eT⟩ : ∃ T : (Fin a.m → ℂ) → ℂ, T = fun q => Θ ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') / D.w825404 (D.e2 (a.w366591 fun _ => -(I * η))) x ^ k := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ T (closedBall 0 ρ) := eT ▸ v821721.w719454 (a1.differentiableOn.comp (by fun_prop) mp) _
  have key : ∀ z y, (∀ j, -η ≤ (z j).im) → D.w062698 (a.w366591 z) x y → ‖f y‖ = ‖T (w555943 z)‖ * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ^ k := fun z y hz t => by
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + fun _ => -(I * η) := ⟨_, (sub_add_cancel _ _).symm⟩
    have e1 := (w109143 D).2.1 a z fun _ => -(I * η)
    have e2 : (ρ : ℂ)⁻¹ • w555943 (z + fun _ => -(I * η)) = fun j => ex (z j / (2 * (3 : ℕ))) := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, e, ofReal_exp, ← exp_neg, w555943, ex, ex, ← exp_add, Pi.add_apply]
      congr 1
      push_cast
      linear_combination (-(Real.pi / 3) * η) * I_sq
    rw [← a2 x' t'.1 o z y (fun j => by have := hz j; simp at this; linarith)
      ((w354353 w109143 X (w038680 w109143 a _) t' (w038680 w109143 a z)).2 (e1 ▸ t)), ← norm_pow, ← norm_mul, e1, w093081, eT]
    simp only [e2]
    congr 1
    rw [mul_pow]
    field_simp
  have w236842 := v821721.w708435 w575353 d (S := s * c ^ k) fun w hw => by
    obtain ⟨z, w337609⟩ : ∃ z : Fin a.m → ℂ, z = fun j => (3 / Real.pi * arg (w j) : ℝ) - I * η := ⟨_, rfl⟩
    have im : ∀ j, -η ≤ (z j).im := fun j => by rw [w337609]; simp only [sub_im, ofReal_im, I_mul_im, ofReal_re, zero_sub, le_refl]
    have nz : ‖z‖ ≤ (4 : ℕ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [w337609]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg w512593, norm_mul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (abs_arg_le_pi (w j)) (by positivity : 0 ≤ 3 / Real.pi)
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this
      rw [Real.norm_eq_abs, Nat.cast_ofNat]
      linarith
    have w784294 : w555943 z = w := funext fun j => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← norm_mul_exp_arg_mul_I (w j), hw, e, ofReal_exp, ← exp_add, w555943, ex, w337609]
      congr 1
      push_cast
      have i : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ this
      linear_combination (-(Real.pi / 3) * η) * I_sq + (arg (w j) * I) * i
    obtain ⟨y, t, w223984, -, w501625⟩ := tr z im
    have p := w931963 nz l
    refine (w181628 (k := k) (w501625.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [← w784294, ← key z y im t]
    exact mul_le_mul_of_nonneg_right (u y ⟨t.1, w223984.trans p⟩) (by positivity)
  have w582664 := closedBall_subset_closedBall (x := (0 : Fin a.m → ℂ)) r
  exact ⟨T, d.mono w582664, fun q m => ⟨w236842 q (w582664 m), fun v ⟨j, w⟩ => by rw [eT]; simp only [a3 v _ (mp q (w582664 m)) ⟨j, by simp [w]⟩, zero_div]⟩,
    fun z y v => key z y fun j => (neg_nonpos.2 w512593).trans (v j)⟩

end w399838.w276988.w700015
