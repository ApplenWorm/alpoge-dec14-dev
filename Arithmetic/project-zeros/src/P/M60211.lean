module

public import P.M17872
public import P.M58629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w883580 w357961 w357961.w080701 w903466

namespace w203252

theorem w223347 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) := by
  have w491374 : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have w860464 : (k : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).1 (by linarith)
      have h3 := (Real.lt_log_iff_exp_lt w491374).1 w860464
      rw [lt_div_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (k * η))]
    · have h2' : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := (div_le_iff₀ hη).1 h2
      have h3 := (Real.log_le_iff_le_exp w491374).1 h2'
      rw [div_le_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : Real.exp (k * η) < μ / h := by
        rw [lt_div_iff₀ hh]; linarith [mul_comm h (Real.exp (k * η))]
      have h4 := (lt_div_iff₀ hη).2 ((Real.lt_log_iff_exp_lt w491374).2 h3)
      linarith
    · have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
        rw [div_le_iff₀ hh]; linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
      exact (div_le_iff₀ hη).2 ((Real.log_le_iff_le_exp w491374).2 h3)

theorem w675771 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (F : ℤ → ℝ) (S : Finset ℤ)
    (hF : ∀ k, k ∉ S → F k = 0) (G : ℝ → ℝ)
    (hG : ∀ μ, 0 < μ → G μ = F (⌈Real.log (μ / h) / η⌉ - 1) / μ) :
    ∫ μ in Set.Ioi (0 : ℝ), G μ = η * ∑ k ∈ S, F k := by
  have ha : ∀ k : ℤ, 0 < h * Real.exp (k * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hb : ∀ k : ℤ, 0 < h * Real.exp ((k + 1) * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hab : ∀ k : ℤ, h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) := fun k =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
  have key : Set.EqOn G (fun μ => ∑ k ∈ S,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun μ => F k * μ⁻¹) μ)
      (Set.Ioi 0) := by
    intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply]
    rw [hG μ hμ']
    have hc : ∀ k ∈ S, (if μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))
        then F k * μ⁻¹ else 0) = if ⌈Real.log (μ / h) / η⌉ - 1 = k then F k * μ⁻¹ else 0 := by
      intro k _
      simp only [w223347 hh hη hμ' k]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
    split_ifs with hmem
    · rw [div_eq_mul_inv]
    · rw [hF _ hmem, zero_div]
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) =
        Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) :=
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha k).le))
    rw [hsub, ← intervalIntegral.integral_of_le (hab k), intervalIntegral.integral_const_mul,
      integral_inv_of_pos (ha k) (hb k)]
    have hq : h * Real.exp ((k + 1) * η) / (h * Real.exp (k * η)) = Real.exp η := by
      rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub]
      congr 1
      ring
    rw [hq, Real.log_exp, mul_comm]
  · intro k _
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (ha k) hx.1))

theorem w267555 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (n : ℕ) (P : w189047) (S : Finset ℤ)
    (hS : ∀ j k, k ∉ S → P j k = 0) :
    w081091 n (P.w321324 h η) (P.w321324 h η) = η * ∑ j ∈ Finset.range n, ∑ k ∈ S, (P j k : ℝ) ^ 2 := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine w675771 hh hη (fun k => (P j k : ℝ) ^ 2) S (fun k hk => by simp [hS j k hk]) _ ?_
  intro μ hμ
  simp only [w189047.w321324, hμ, ↓reduceIte, sq]

theorem w303606 {m F : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range m, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = F := by
  have h1 : ∀ j, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = if j < F then 1 else 0 := fun j => by
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_boole]
  have h2 : (Finset.range m).filter (fun j => j < F) = Finset.range F := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h2, Finset.card_range]

theorem w016050 {n F m : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range n, (if j < F then (1 : ℝ) else 0) ≤ m := by
  rw [Finset.sum_boole]
  have h1 : ((Finset.range n).filter (fun j => j < F)).card ≤ F := by
    calc ((Finset.range n).filter (fun j => j < F)).card ≤ (Finset.range F).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            exact hj.2
      _ = F := Finset.card_range F
  exact_mod_cast h1.trans hF

theorem w956584 {η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} (F : ℤ → ℕ) (hF : ∀ k, F k ≤ m) :
    (w189047.w225257 F).wt η m k₀ k₁ =
      ∑ k ∈ Finset.Ico k₀ k₁, (F k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  unfold w189047.wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← w303606 (hF k)]
  rfl

variable {σ Pl w776805 : Type}

theorem w347428 (e : w561867 Pl w776805 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : w352927 e h η lam A f (e.up π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        w716736 A f (e.up π) j k - w561867.v054334 h η lam k else w716736 A f (e.up π) j k := by
  show w352927 e h η lam A f (e (Sum.inl (π, 0))) j k = _
  simp only [w352927, w561867.w203862, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem w127112 (e : w561867 Pl w776805 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : w352927 e h η lam A f (e.lo π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        w716736 A f (e.lo π) j k + w561867.v054334 h η lam k else w716736 A f (e.lo π) j k := by
  show w352927 e h η lam A f (e (Sum.inl (π, 1))) j k = _
  simp only [w352927, w561867.w203862, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem w691062 (e : w561867 Pl w776805 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (α : σ)
    (hα : ∀ p, e (Sum.inl p) ≠ α) (j : ℕ) (k : ℤ) :
    w352927 e h η lam A f α j k = w716736 A f α j k := by
  simp only [w352927, w561867.w203862]
  rcases hs : e.symm α with p | i
  · exact absurd (show e (Sum.inl p) = α by rw [← hs, Equiv.apply_symm_apply]) (hα p)
  · rfl

theorem w861192 {lam η h A φ w465394 w926895 : ℝ} (hη : 0 < η) (hh : 0 < h) (w671926 : 0 ≤ A) (hA1 : A ≤ 1)
    (w018247 : 0 ≤ φ) (hlφ : lam * φ = h * w926895) (w400209 : w926895 ≤ 19 / 10) (w076856 : 0 < w465394)
    (w265388 : w926895 = w465394 * Real.exp η) (w194475 : w465394 = w926895 * Real.exp (-η)) :
    lam * η * (2 * A * φ - 2 * φ ^ 2) / 2 ≤ A * h * (w926895 - w465394) + h * η * (19 / 10 * η) := by
  have w213534 : 0 < w926895 := by rw [w265388]; exact mul_pos w076856 (Real.exp_pos η)
  have hx1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) w076856.le
  have hx2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) w213534.le
  rw [← w265388] at hx1
  rw [← w194475] at hx2
  have w289730 : η * w926895 ≤ (1 + η) * (w926895 - w465394) := by nlinarith
  have w427730 : w926895 - w465394 ≤ η * w926895 := by nlinarith
  have w647932 : 0 ≤ w926895 - w465394 := by nlinarith [mul_pos w076856 hη]
  have w318764 : 0 ≤ A * h := mul_nonneg w671926 hh.le
  have w356085 : 0 ≤ h * η := (mul_pos hh hη).le
  have w546225 : A * (w926895 - w465394) ≤ 1 * (η * w926895) := mul_le_mul hA1 w427730 w647932 zero_le_one
  have w424931 : η * A * (lam * φ) - η * φ * (lam * φ) ≤ η * A * (h * w926895) := by
    rw [hlφ]
    nlinarith [mul_nonneg (mul_nonneg hη.le w018247) (mul_nonneg hh.le w213534.le)]
  calc lam * η * (2 * A * φ - 2 * φ ^ 2) / 2
      = η * A * (lam * φ) - η * φ * (lam * φ) := by ring
    _ ≤ η * A * (h * w926895) := w424931
    _ = A * h * (η * w926895) := by ring
    _ ≤ A * h * ((1 + η) * (w926895 - w465394)) := mul_le_mul_of_nonneg_left w289730 w318764
    _ ≤ A * h * (w926895 - w465394) + h * η * (19 / 10 * η) := by
        nlinarith [mul_le_mul_of_nonneg_left w546225 w356085,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w400209 hη.le) w356085]

theorem w688582 {A φ : ℝ} (hA : 1 / 2 ≤ A) (w018247 : 0 ≤ φ) (w192227 : φ ≤ 1 / 8) :
    2 * A * φ - 2 * φ ^ 2 ≤ 7 / 16 * A ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 w192227) (by linarith : (0 : ℝ) ≤ 3 / 8 - φ),
    mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 w192227), sq_nonneg (A - 1 / 2)]

theorem w942303 {A φ : ℝ} (w018247 : 0 ≤ φ) (hφA : φ ≤ A) : 0 ≤ 2 * A * φ - 2 * φ ^ 2 := by
  nlinarith [mul_nonneg w018247 (sub_nonneg.2 hφA)]

theorem w067870 {η Q s m c : ℝ} (hη : 0 ≤ η) (hQ : Q ≤ c * (s * m)) (hs : s * η ≤ 9 / 10) (hm : 0 ≤ m)
    (hc : 0 ≤ c) : η * Q ≤ m * c := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hη, mul_le_mul_of_nonneg_right hs (mul_nonneg hm hc),
    mul_nonneg hm hc]

theorem w909485 {h η s p c : ℝ} (w356085 : 0 ≤ h * η) (hs : s * η ≤ 9 / 10) (hp0 : 0 ≤ p) (hpc : p ≤ c) :
    p * (s * (h * η * (19 / 10 * η))) ≤ 2 * h * η * c := by
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hp0 w356085), mul_le_mul_of_nonneg_left hpc w356085,
    mul_nonneg w356085 (hp0.trans hpc)]

theorem w799019 {η Q Q' : ℝ} (hη : 0 ≤ η) (w038899 : 9 / 16 * Q ≤ Q') :
    3 / 4 * Real.sqrt (η * Q) ≤ Real.sqrt (η * Q') := by
  calc 3 / 4 * Real.sqrt (η * Q) = Real.sqrt (9 / 16 * (η * Q)) := by
        rw [Real.sqrt_mul (show (0 : ℝ) ≤ 9 / 16 by norm_num) (η * Q), show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (η * Q') := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left w038899 hη])


end w203252

end w920300.w502244.w767491
