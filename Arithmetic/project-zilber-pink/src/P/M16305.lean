import P.M54694

set_option autoImplicit false

noncomputable section
namespace w810138.v028199.w413139
open Matrix Filter Topology

theorem w022664 (c t : ℝ) (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-(c * (n - t) ^ 2)) := by
  have h0 : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using Real.summable_exp_neg_nat
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (h0.mul_left (Real.exp (|t| + 1 / c)))
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : |(n : ℝ)| - |t| ≤ |(n : ℝ) - t| := abs_sub_abs_le_abs_sub _ _
  have h2 : |(n : ℝ) - t| - c * |(n : ℝ) - t| ^ 2 ≤ 1 / c := by
    rw [le_div_iff₀ hc]
    nlinarith [sq_nonneg (c * |(n : ℝ) - t| - 1), mul_nonneg hc.le (abs_nonneg ((n : ℝ) - t))]
  rw [sq_abs] at h2
  linarith

theorem w325460 {g : ℕ} (f : Fin g → ℤ → ℝ) (h0 : ∀ a n, 0 ≤ f a n) (hf : ∀ a, Summable (f a)) :
    Summable fun n : Fin g → ℤ => ∏ a, f a (n a) := by
  classical
  refine summable_of_sum_le (c := ∏ a, ∑' n, f a n)
    (fun n => Finset.prod_nonneg fun a _ => h0 a _) fun s => ?_
  calc ∑ n ∈ s, ∏ a, f a (n a)
      ≤ ∑ n ∈ Fintype.piFinset (fun a => s.image fun n => n a), ∏ a, f a (n a) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => Fintype.mem_piFinset.2 fun a => Finset.mem_image_of_mem _ hn)
          fun n _ _ => Finset.prod_nonneg fun a _ => h0 a _
    _ = ∏ a, ∑ x ∈ s.image (fun n => n a), f a x := (Finset.prod_univ_sum _ _).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun a _ => Finset.sum_nonneg fun x _ => h0 a x)
        fun a _ => (hf a).sum_le_tsum _ fun x _ => h0 a x

theorem w098123 {g K : ℕ} (w : Fin K → Fin g → ℤ) (ζ : Fin K → ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ v918804 w ζ *ᵥ u = ∑ j, ζ j * (∑ a, (w j a : ℂ) * u a) ^ 2 := by
  simp only [dotProduct, mulVec, v918804, Matrix.of_apply, sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

theorem w108822 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    ((fun a => (u a : ℂ)) ⬝ᵥ τ *ᵥ fun a => (u a : ℂ)).im = u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  simp [dotProduct, mulVec]

theorem w290733 (ha : w787185) {g K : ℕ} (M : ℕ) (hM : 0 < M) (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) (k : Fin g → ℤ) (co : (Fin g → ℤ) → ℂ)
    (w734129 : ∀ n, ‖co n‖ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (w745872 ζ) = ∑' n : Fin g → ℤ, co n * Complex.exp
      (2 * Real.pi * Complex.I * (((fun a => (n a : ℂ) - k a / M) ⬝ᵥ v918804 w ζ *ᵥ
        fun a => (n a : ℂ) - k a / M) / 2))) ∧
      ∀ q ∈ closure (w745872 '' {ζ | ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (v918804 w ζ).map Complex.im *ᵥ m}),
        AnalyticAt ℂ F q := by
  choose w' hw' using hw
  have w646646 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  let u : (Fin g → ℤ) → Fin g → ℝ := fun n a => (n a : ℝ) - k a / M
  let α : (Fin g → ℤ) → Fin K → ℕ := fun n j => 2 * (∑ a, w' j a * (M * n a - k a)).natAbs ^ 2
  have hα : ∀ n j, (α n j : ℝ) = (∑ a, (w j a : ℝ) * u n a) ^ 2 / 2 := by
    intro n j
    have : ∑ a, (w j a : ℝ) * u n a = 2 * ((∑ a, w' j a * (M * n a - k a) : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hw', u]
      push_cast
      field_simp
    rw [this]
    simp only [α, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Nat.cast_ofNat]
    ring
  have hq : ∀ n ζ, ((fun a => (u n a : ℂ)) ⬝ᵥ v918804 w ζ *ᵥ fun a => (u n a : ℂ)) / 2 =
      ∑ j, ζ j * (α n j : ℂ) := by
    intro n ζ
    rw [w098123, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((α n j : ℝ) : ℂ) = (((∑ a, (w j a : ℝ) * u n a) ^ 2 / 2 : ℝ) : ℂ) := by rw [hα]
    push_cast at this
    rw [this]
    ring
  have hp : ∀ n ζ, ∏ j, w745872 ζ j ^ α n j =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, ζ j * (α n j : ℂ)) := by
    intro n ζ
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [w745872, ← Complex.exp_nat_mul]
    congr 1
    ring
  refine ⟨fun x => ∑' n, co n * ∏ j, x j ^ α n j, fun ζ => tsum_congr fun n => ?_, fun q hq' => ?_⟩
  · rw [hp, ← hq]
    simp [u]
  set w351293 : ℝ := ∑ j, ∑ a, (w j a : ℝ) ^ 2 with w524708
  have w814089 : 0 ≤ w351293 := by positivity
  set η : ℝ := c / (w351293 + 1) with hη
  have w458178 : 0 < η := by positivity
  have w387727 : η * w351293 ≤ c := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have he : 1 < Real.exp η := Real.one_lt_exp_iff.2 w458178
  have hO : ∀ᶠ x in 𝓝 q, ∀ j, q j ≠ 0 → ‖q j‖ < ‖x j‖ * Real.exp η := by
    refine eventually_all.2 fun j => ?_
    by_cases h : q j = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have hcont : ContinuousAt (fun x : Fin K → ℂ => ‖x j‖ * Real.exp η) q :=
        ((continuous_apply j).norm.mul continuous_const).continuousAt
      have := hcont.eventually (lt_mem_nhds (lt_mul_of_one_lt_right (norm_pos_iff.2 h) he))
      exact this.mono fun x hx _ => hx
  obtain ⟨x, hx, ζ, hζ, rfl⟩ := mem_closure_iff_nhds.1 hq' _ hO
  refine ha K _ co α (fun j => ‖w745872 ζ j‖ * Real.exp η) q (fun j => ?_) ?_
  · by_cases h : q j = 0
    · rw [h, norm_zero]
      exact mul_pos (norm_pos_iff.2 (Complex.exp_ne_zero _)) (Real.exp_pos _)
    · exact hx j h
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (w325460 (fun a n => Real.exp (-(c * (n - (k a : ℝ) / M) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun a => w022664 c _ hc)
  refine (mul_le_of_le_one_left (by positivity) (w734129 n)).trans ?_
  have e1 : ∏ j, (‖w745872 ζ j‖ * Real.exp η) ^ α n j =
      ‖∏ j, w745872 ζ j ^ α n j‖ * Real.exp (η * ∑ j, (α n j : ℝ)) := by
    rw [norm_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, norm_pow, ← Real.exp_nat_mul, mul_comm η]
  have e2 : ∀ z : ℂ, (2 * Real.pi * Complex.I * (z / 2)).re = -(Real.pi * z.im) := by
    intro z
    simp
    ring
  rw [e1, hp, ← hq, Complex.norm_exp, e2, w108822, ← Real.exp_add, ← Real.exp_sum, Real.exp_le_exp]
  have w747348 := hζ (u n)
  have w277002 : 0 ≤ ∑ a, u n a ^ 2 := by positivity
  have w583709 : ∑ j, (α n j : ℝ) ≤ w351293 * ∑ a, u n a ^ 2 := by
    rw [w524708, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hα]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => (w j a : ℝ)) (u n)
    nlinarith [sq_nonneg (∑ a, (w j a : ℝ) * u n a)]
  have w694113 : ∑ a, -(c * ((n a : ℝ) - (k a : ℝ) / M) ^ 2) = -(c * ∑ a, u n a ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [w694113]
  have w462446 := mul_le_mul_of_nonneg_left w583709 w458178.le
  have w810668 := mul_le_mul_of_nonneg_right w387727 w277002
  have w623347 := mul_nonneg hc.le w277002
  nlinarith [Real.pi_gt_three]

end w810138.v028199.w413139
