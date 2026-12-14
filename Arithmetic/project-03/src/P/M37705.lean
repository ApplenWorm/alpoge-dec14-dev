module
public import P.M35908

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex Filter

variable {g : ℕ}

private lemma w678215 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have w579418 : ∀ x : Fin g → ℝ, ∑ i, |x i| = 0 → x = 0 := fun x hx => funext fun i =>
    abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hx i
      (Finset.mem_univ i))
  have hmem : ∀ x : Fin g → ℝ, ∑ i, |x i| ≠ 0 → ∑ i, |((∑ i, |x i|)⁻¹ • x) i| = 1 := by
    intro x hx
    have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg h0, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hx
  have w269974 : ∀ (x : Fin g → ℝ) (s : ℝ),
      (s • x) ⬝ᵥ Y *ᵥ (s • x) = s ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
    intro x s
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hcont : Continuous fun x : Fin g → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hSc : IsCompact {x : Fin g → ℝ | ∑ i, |x i| = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin g → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← show ∑ i, |x i| = 1 from hx]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rcases Set.eq_empty_or_nonempty {x : Fin g → ℝ | ∑ i, |x i| = 1} with hE | w713276
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : ∑ i, |x i| = 0
    · simp [w579418 x hx]
    · have h := hmem x hx
      have : (∑ i, |x i|)⁻¹ • x ∈ {x : Fin g → ℝ | ∑ i, |x i| = 1} := h
      rw [hE] at this
      exact absurd this (Set.notMem_empty _)
  · obtain ⟨x₀, hx₀, w159613⟩ := hSc.exists_isMinOn w713276 hcont.continuousOn
    have w867179 : x₀ ≠ 0 := by
      rintro rfl
      simp at hx₀
    have hc : 0 < x₀ ⬝ᵥ Y *ᵥ x₀ := by simpa using hY.dotProduct_mulVec_pos w867179
    refine ⟨_, hc, fun x => ?_⟩
    by_cases hx : ∑ i, |x i| = 0
    · simp [w579418 x hx]
    · have h1 : x₀ ⬝ᵥ Y *ᵥ x₀ ≤ (∑ i, |x i|)⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
        rw [← w269974]
        exact isMinOn_iff.1 w159613 _ (hmem x hx)
      have h2 : 0 < (∑ i, |x i|) ^ 2 :=
        pow_pos (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Ne.symm hx)) 2
      calc x₀ ⬝ᵥ Y *ᵥ x₀ * (∑ i, |x i|) ^ 2
          ≤ (∑ i, |x i|)⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * (∑ i, |x i|) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 h2.le
        _ = x ⬝ᵥ Y *ᵥ x := by field_simp

private lemma w941081 (X : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ((fun j => (x j : ℂ)) ⬝ᵥ X *ᵥ fun j => (x j : ℂ)).im = x ⬝ᵥ X.map im *ᵥ x := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma w282374 {X : Matrix (Fin g) (Fin g) ℂ} {K : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ K) (x : Fin g → ℝ) :
    ‖(fun j => (x j : ℂ)) ⬝ᵥ X *ᵥ fun j => (x j : ℂ)‖ ≤ K * (∑ i, |x i|) ^ 2 := by
  show ‖∑ i, (x i : ℂ) * ∑ j, X i j * (x j : ℂ)‖ ≤ _
  calc _ ≤ ∑ i, |x i| * ∑ j, K * |x j| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg _)
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hX i j) (abs_nonneg _)
    _ = K * (∑ i, |x i|) ^ 2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private lemma w023213 (p : w574215 g) (i j : Fin g) :
    ‖w629181 p i j‖ ≤ 2 := by
  have h : ∀ a b : Fin g, ‖(Matrix.single a b (1 : ℂ)) i j‖ ≤ 1 := by
    intro a b
    rw [Matrix.single_apply]
    split_ifs <;> simp
  calc ‖w629181 p i j‖
      ≤ ‖(Matrix.single p.1.1 p.1.2 (1 : ℂ)) i j‖ + ‖(Matrix.single p.1.2 p.1.1 (1 : ℂ)) i j‖ := by
        rw [w629181, Matrix.add_apply]
        exact norm_add_le _ _
    _ ≤ 2 := by linarith [h p.1.1 p.1.2, h p.1.2 p.1.1]

private lemma w765379 {ι : Type*} (s : Finset ι) (t : ι → ℂ)
    (E : ι → Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ (∑ p ∈ s, t p • E p) *ᵥ u = ∑ p ∈ s, t p * (u ⬝ᵥ E p *ᵥ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, ih,
      smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma w791231 (τ : Matrix (Fin g) (Fin g) ℂ)
    (t : w574215 g → ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ w730529 τ t *ᵥ u = u ⬝ᵥ τ *ᵥ u + ∑ p, t p * (u ⬝ᵥ w629181 p *ᵥ u) := by
  rw [w730529, add_mulVec, dotProduct_add, w765379]

private lemma w281344 {τ : Matrix (Fin g) (Fin g) ℂ} {c : ℝ}
    (hc : ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {t : w574215 g → ℂ}
    (ht : 4 * ((Fintype.card (w574215 g) : ℝ) + 1) * ‖t‖ ≤ c) (x : Fin g → ℝ) :
    c / 2 * (∑ i, |x i|) ^ 2 ≤
      ((fun j => (x j : ℂ)) ⬝ᵥ w730529 τ t *ᵥ fun j => (x j : ℂ)).im := by
  have hsum : ‖∑ p, t p * ((fun j => (x j : ℂ)) ⬝ᵥ w629181 p *ᵥ fun j => (x j : ℂ))‖ ≤
      (Fintype.card (w574215 g) : ℝ) * ‖t‖ * (2 * (∑ i, |x i|) ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p, ‖t p * ((fun j => (x j : ℂ)) ⬝ᵥ w629181 p *ᵥ fun j => (x j : ℂ))‖
        ≤ ∑ _p : w574215 g, ‖t‖ * (2 * (∑ i, |x i|) ^ 2) :=
          Finset.sum_le_sum fun p _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm t p)
              (w282374 (w023213 p) x)
              (norm_nonneg _) (norm_nonneg _)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have w588651 := abs_le.1 ((abs_im_le_norm _).trans hsum)
  rw [w791231, add_im, w941081]
  have w344415 : 0 ≤ (∑ i, |x i|) ^ 2 := sq_nonneg _
  have h1 := mul_nonneg (sub_nonneg.2 ht) w344415
  have h2 := mul_nonneg (norm_nonneg t) w344415
  nlinarith [hc x, w588651.1]

private lemma w897480 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x)
    {t : w574215 g → ℂ} (ht : 4 * ((Fintype.card (w574215 g) : ℝ) + 1) * ‖t‖ ≤ c) :
    w137641 (w730529 τ t) := by
  have hE : ∀ p : w574215 g, (w629181 p)ᵀ = w629181 p := fun p => by
    simp [w629181, transpose_add, add_comm]
  have hsymm : (w730529 τ t).IsSymm := by
    simp only [Matrix.IsSymm, w730529, transpose_add, transpose_sum, transpose_smul, hE,
      hτ.eq]
  refine ⟨hsymm, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_⟩
  · simp [hsymm.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hs : 0 < ∑ i, |x i| :=
      Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.2 hi⟩
    have h := w281344 hc ht x
    rw [w941081] at h
    simp only [star_trivial]
    nlinarith [pow_pos hs 2]

private lemma w483206 {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-(a * |(k : ℝ)|)) := by
  have hg : Summable fun n : ℕ => Real.exp (-a) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  refine Summable.of_nat_of_neg (hg.congr fun n => ?_) (hg.congr fun n => ?_)
  · rw [← Real.exp_nat_mul]
    congr 1
    simp only [Int.cast_natCast, Nat.abs_cast]
    ring
  · rw [← Real.exp_nat_mul]
    congr 1
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    ring

private lemma w110301 {a : ℝ} (ha : 0 < a) (v : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => Real.exp (-(a * ∑ j, |(n j : ℝ) + v j|)) := by
  classical
  let f : Fin g → ℤ → ℝ := fun j k => Real.exp (a * |v j|) * Real.exp (-(a * |(k : ℝ)|))
  have hf : ∀ j, Summable (f j) := fun j => (w483206 ha).mul_left _
  have w029106 : ∀ j k, 0 ≤ f j k := fun j k => by positivity
  have w728137 : Summable fun n : Fin g → ℤ => ∏ j, f j (n j) := by
    refine summable_of_sum_le (c := ∏ j, ∑' k, f j k)
      (fun n => Finset.prod_nonneg fun j _ => w029106 j _) fun s => ?_
    let U : Finset ℤ := s.biUnion fun n => Finset.univ.image n
    have hs : s ⊆ Fintype.piFinset fun _ : Fin g => U := fun n hn =>
      Fintype.mem_piFinset.2 fun j =>
        Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
    calc ∑ n ∈ s, ∏ j, f j (n j) ≤ ∑ n ∈ Fintype.piFinset fun _ : Fin g => U, ∏ j, f j (n j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun n _ _ =>
            Finset.prod_nonneg fun j _ => w029106 j _
      _ = ∏ j, ∑ k ∈ U, f j k := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ j, ∑' k, f j k := Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun k _ => w029106 j k)
          fun j _ => (hf j).sum_le_tsum U fun k _ => w029106 j k
  refine w728137.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  have w354342 : ∏ j, f j (n j) = Real.exp (∑ j, (a * |v j| + -(a * |(n j : ℝ)|))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => (Real.exp_add _ _).symm
  rw [w354342, Real.exp_le_exp, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := abs_add_le ((n j : ℝ) + v j) (-(v j))
  simp only [add_neg_cancel_right, abs_neg] at h
  nlinarith

private lemma w618612 {k : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    Real.exp (-(k * s ^ 2)) ≤ Real.exp k * Real.exp (-(k * s)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hk (sq_nonneg (s - 1 / 2))]

private lemma w316192 {k : ℝ} (hk : 0 < k) (s : ℝ) :
    s ^ 2 * Real.exp (-(k * s ^ 2)) ≤ 2 / k * Real.exp k * Real.exp (-(k * s)) := by
  have h1 : k / 2 * s ^ 2 ≤ Real.exp (k / 2 * s ^ 2) := by
    linarith [Real.add_one_le_exp (k / 2 * s ^ 2)]
  have h2 : Real.exp (k / 2 * s ^ 2) * Real.exp (-(k * s ^ 2)) ≤
      Real.exp k * Real.exp (-(k * s)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hk.le (sq_nonneg (s - 1))]
  calc s ^ 2 * Real.exp (-(k * s ^ 2)) = 2 / k * (k / 2 * s ^ 2 * Real.exp (-(k * s ^ 2))) := by
        field_simp
    _ ≤ 2 / k * (Real.exp (k / 2 * s ^ 2) * Real.exp (-(k * s ^ 2))) := by gcongr
    _ ≤ 2 / k * (Real.exp k * Real.exp (-(k * s))) := by gcongr
    _ = 2 / k * Real.exp k * Real.exp (-(k * s)) := by ring

private def w362851 (M : ℕ) (a : Fin g → Fin M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => n j + ((a j : ℕ) : ℝ) / M

private def w178543 (M : ℕ) (c : w935068 g M) (X : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) : ℂ :=
  Real.pi * I * ((fun j => (w362851 M c.1 n j : ℂ)) ⬝ᵥ X *ᵥ
      fun j => (w362851 M c.1 n j : ℂ)) +
    2 * Real.pi * I * ((fun j => (w362851 M c.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ))

private lemma w084414 (M : ℕ) (c : w935068 g M)
    (X : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖cexp (w178543 M c X n)‖ = Real.exp (-(Real.pi *
      ((fun j => (w362851 M c.1 n j : ℂ)) ⬝ᵥ X *ᵥ
        fun j => (w362851 M c.1 n j : ℂ)).im)) := by
  have hB : ((fun j => (w362851 M c.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ)) =
      ((w362851 M c.1 n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [Complex.norm_exp, w178543, hB]
  congr 1
  simp [Complex.mul_re]

private def w948217 (x : Fin g → ℝ) : (w574215 g → ℂ) →L[ℂ] ℂ :=
  ∑ p, (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ w629181 p *ᵥ fun j => (x j : ℂ))) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w574215 g => ℂ) p

private lemma w300913 (M : ℕ) (c : w935068 g M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : w574215 g → ℂ) (n : Fin g → ℤ) :
    w178543 M c (w730529 τ t) n =
      w178543 M c τ n + w948217 (w362851 M c.1 n) t := by
  have hL : w948217 (w362851 M c.1 n) t = ∑ p, t p * (Real.pi * I *
      ((fun j => (w362851 M c.1 n j : ℂ)) ⬝ᵥ w629181 p *ᵥ
        fun j => (w362851 M c.1 n j : ℂ))) := by
    simp only [w948217, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hL, w178543, w178543, w791231, mul_add, Finset.mul_sum]
  have : ∀ p, (Real.pi : ℂ) * I * (t p * ((fun j => (w362851 M c.1 n j : ℂ)) ⬝ᵥ
      w629181 p *ᵥ fun j => (w362851 M c.1 n j : ℂ))) =
      t p * (Real.pi * I * ((fun j => (w362851 M c.1 n j : ℂ)) ⬝ᵥ w629181 p *ᵥ
        fun j => (w362851 M c.1 n j : ℂ))) := fun p => by ring
  simp only [this]
  ring

private lemma w202066 (x : Fin g → ℝ) :
    ‖w948217 x‖ ≤
      (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi * (∑ j, |x j|) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
  simp only [w948217, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p, ‖(Real.pi : ℂ) * I * ((fun j => (x j : ℂ)) ⬝ᵥ w629181 p *ᵥ
          fun j => (x j : ℂ)) * t p‖
      ≤ ∑ _p : w574215 g, 2 * Real.pi * (∑ j, |x j|) ^ 2 * ‖t‖ :=
        Finset.sum_le_sum fun p _ => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, mul_one]
          have h1 := w282374 (w023213 p) x
          have h2 := norm_le_pi_norm t p
          have h3 : 0 ≤ ‖t p‖ := norm_nonneg _
          have h4 := Real.pi_pos
          calc Real.pi * ‖(fun j => (x j : ℂ)) ⬝ᵥ w629181 p *ᵥ fun j => (x j : ℂ)‖ *
                ‖t p‖ ≤ Real.pi * (2 * (∑ j, |x j|) ^ 2) * ‖t‖ := by gcongr
            _ = _ := by ring
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring


private def w349957 (x : Fin g → ℝ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, (2 * Real.pi * I * (x j : ℂ)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j

private lemma w472683 (x : Fin g → ℝ) (z : Fin g → ℂ) :
    w349957 x z = 2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ z) := by
  simp only [w349957, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma w557049 (x : Fin g → ℝ) :
    ‖w349957 x‖ ≤ 2 * Real.pi * ∑ j, |x j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp only [w349957, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two, mul_one]
  have h1 := norm_le_pi_norm z j
  have h2 := Real.pi_pos
  have h3 := abs_nonneg (x j)
  calc 2 * Real.pi * |x j| * ‖z j‖ ≤ 2 * Real.pi * |x j| * ‖z‖ := by gcongr
    _ = _ := by ring

private def w521433 (x : Fin g → ℝ) :
    (w574215 g → ℂ) × (Fin g → ℂ) →L[ℂ] ℂ :=
  (w948217 x).comp (ContinuousLinearMap.fst ℂ _ _) +
    (w349957 x).comp (ContinuousLinearMap.snd ℂ _ _)

private lemma w432249 (x : Fin g → ℝ) (p : (w574215 g → ℂ) × (Fin g → ℂ)) :
    w521433 x p = w948217 x p.1 + w349957 x p.2 := rfl

private lemma w026700 (x : Fin g → ℝ) :
    ‖w521433 x‖ ≤
      ((Fintype.card (w574215 g) : ℝ) * (2 * Real.pi) + 2 * Real.pi) *
        (1 + (∑ j, |x j|) ^ 2) := by
  have hS : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := w202066 x
  have h2 := w557049 x
  have hsum : ‖w521433 x‖ ≤ ‖w948217 x‖ + ‖w349957 x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
    rw [w432249, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((w948217 x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
    · exact ((w349957 x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))
  have hpi := Real.pi_pos
  have hcard : (0 : ℝ) ≤ (Fintype.card (w574215 g) : ℝ) := Nat.cast_nonneg _
  have hle : ∑ j, |x j| ≤ 1 + (∑ j, |x j|) ^ 2 := by nlinarith [sq_nonneg (∑ j, |x j| - 1)]
  nlinarith [mul_nonneg hcard hpi.le, mul_le_mul_of_nonneg_left hle hpi.le]

private def w401516 (M : ℕ) (c : w935068 g M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) (p : (w574215 g → ℂ) × (Fin g → ℂ)) : ℂ :=
  cexp (w178543 M c (w730529 τ p.1) n + w349957 (w362851 M c.1 n) p.2)

private lemma w630433 (M : ℕ) (c : w935068 g M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p : (w574215 g → ℂ) × (Fin g → ℂ)) :
    w304546 M (w730529 τ p.1) p.2 c = ∑' n, w401516 M c τ n p := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => (w362851 M c.1 n j : ℂ)) =
      fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    simp [w362851]
  have hb : (fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = fun j => ((c.2 j : ℕ) : ℂ) / M := by
    funext j
    push_cast
    rfl
  simp only [w401516, w178543, w472683, hu, hb]
  rw [show (fun j => p.2 j + ((c.2 j : ℕ) : ℂ) / M) =
    p.2 + fun j => ((c.2 j : ℕ) : ℂ) / M from rfl, dotProduct_add]
  congr 1
  ring

private lemma w925074 (M : ℕ) (c : w935068 g M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) (p : (w574215 g → ℂ) × (Fin g → ℂ)) :
    HasFDerivAt (w401516 M c τ n)
      (w401516 M c τ n p • w521433 (w362851 M c.1 n)) p := by
  have h : w401516 M c τ n = fun q =>
      cexp (w178543 M c τ n + w521433 (w362851 M c.1 n) q) := by
    funext q
    rw [w401516, w300913, w432249, add_assoc]
  rw [h]
  exact ((w521433 _).hasFDerivAt.const_add _).cexp

private lemma w430897 {c : ℝ} (hc : 0 < c) (b s : ℝ) :
    b * s ≤ b ^ 2 / (Real.pi * c) + Real.pi * c / 4 * s ^ 2 := by
  have hpc : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  have h : b ^ 2 / (Real.pi * c) + Real.pi * c / 4 * s ^ 2 - b * s =
      (Real.pi * c * s - 2 * b) ^ 2 / (4 * (Real.pi * c)) := by
    field_simp
    ring
  have h0 : 0 ≤ (Real.pi * c * s - 2 * b) ^ 2 / (4 * (Real.pi * c)) := by positivity
  linarith

private lemma w840177 {M : ℕ} (ch : w935068 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x)
    {R : ℝ} (n : Fin g → ℤ) {p : (w574215 g → ℂ) × (Fin g → ℂ)}
    (ht : 4 * ((Fintype.card (w574215 g) : ℝ) + 1) * ‖p.1‖ ≤ c) (hz : ‖p.2‖ ≤ R) :
    ‖w401516 M ch τ n p‖ ≤ Real.exp ((2 * Real.pi * R) ^ 2 / (Real.pi * c)) *
      Real.exp (-(Real.pi * c / 4 * (∑ j, |w362851 M ch.1 n j|) ^ 2)) := by
  set S := ∑ j, |w362851 M ch.1 n j| with w677583
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA : ‖cexp (w178543 M ch (w730529 τ p.1) n)‖ ≤
      Real.exp (-(Real.pi * c / 2 * S ^ 2)) := by
    rw [w084414, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left
      (w281344 hc ht (w362851 M ch.1 n)) Real.pi_pos.le
    linarith
  have hB : ‖cexp (w349957 (w362851 M ch.1 n) p.2)‖ ≤ Real.exp (2 * Real.pi * R * S) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans (((w349957 _).le_opNorm _).trans ?_)
    have h1 := w557049 (w362851 M ch.1 n)
    calc ‖w349957 (w362851 M ch.1 n)‖ * ‖p.2‖ ≤ 2 * Real.pi * S * R :=
          mul_le_mul h1 hz (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [w401516, Complex.exp_add, norm_mul]
  calc _ ≤ Real.exp (-(Real.pi * c / 2 * S ^ 2)) * Real.exp (2 * Real.pi * R * S) :=
        mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h := w430897 hc0 (2 * Real.pi * R) S
        linarith

private lemma w460125 (M : ℕ) (ch : w935068 g M)
    {τ : Matrix (Fin g) (Fin g) ℂ} {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℂ 1 (fun p => ∑' n, w401516 M ch τ n p)
      (Metric.ball (0 : w574215 g → ℂ) (c / (4 * ((Fintype.card (w574215 g) : ℝ) + 1))) ×ˢ
        Metric.ball (0 : Fin g → ℂ) R) := by
  have hN : (0 : ℝ) < 4 * ((Fintype.card (w574215 g) : ℝ) + 1) := by positivity
  set s := Metric.ball (0 : w574215 g → ℂ) (c / (4 * ((Fintype.card (w574215 g) : ℝ) + 1)))
    ×ˢ Metric.ball (0 : Fin g → ℂ) R with hs
  have w740289 : ∀ p ∈ s, 4 * ((Fintype.card (w574215 g) : ℝ) + 1) * ‖p.1‖ ≤ c ∧ ‖p.2‖ ≤ R := by
    rintro p ⟨h1, h2⟩
    rw [mem_ball_zero_iff, lt_div_iff₀ hN] at h1
    rw [mem_ball_zero_iff] at h2
    exact ⟨by linarith, h2.le⟩
  have hsopen : IsOpen s := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hk : 0 < Real.pi * c / 4 := by positivity
  set D := Real.exp ((2 * Real.pi * R) ^ 2 / (Real.pi * c)) with hD
  set K := (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi) + 2 * Real.pi with hK
  have hK0 : 0 ≤ K := by positivity
  have hnorm : ∀ n, ∀ p ∈ s, ‖w401516 M ch τ n p‖ ≤
      D * Real.exp (-(Real.pi * c / 4 * (∑ j, |w362851 M ch.1 n j|) ^ 2)) :=
    fun n p hp => w840177 ch hc0 hc n (w740289 p hp).1 (w740289 p hp).2
  have hE : Summable fun n : Fin g → ℤ =>
      Real.exp (-(Real.pi * c / 4 * ∑ j, |w362851 M ch.1 n j|)) :=
    w110301 hk fun j => ((ch.1 j : ℕ) : ℝ) / M
  have hV : Summable fun n : Fin g → ℤ => D * K * ((Real.exp (Real.pi * c / 4) +
      2 / (Real.pi * c / 4) * Real.exp (Real.pi * c / 4)) *
        Real.exp (-(Real.pi * c / 4 * ∑ j, |w362851 M ch.1 n j|))) :=
    (hE.mul_left _).mul_left _
  have hbound : ∀ n, ∀ p ∈ s, ‖w401516 M ch τ n p • w521433 (w362851 M ch.1 n)‖ ≤
      D * K * ((Real.exp (Real.pi * c / 4) +
        2 / (Real.pi * c / 4) * Real.exp (Real.pi * c / 4)) *
          Real.exp (-(Real.pi * c / 4 * ∑ j, |w362851 M ch.1 n j|))) := by
    intro n p hp
    rw [norm_smul]
    set S := ∑ j, |w362851 M ch.1 n j| with w677583
    have h1 := hnorm n p hp
    have h2 := w026700 (w362851 M ch.1 n)
    have h3 := w316192 hk S
    have h4 := w618612 hk.le S
    have hD0 : 0 ≤ D * K := mul_nonneg (Real.exp_pos _).le hK0
    calc _ ≤ D * Real.exp (-(Real.pi * c / 4 * S ^ 2)) * (K * (1 + S ^ 2)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = D * K * (Real.exp (-(Real.pi * c / 4 * S ^ 2)) +
          S ^ 2 * Real.exp (-(Real.pi * c / 4 * S ^ 2))) := by ring
      _ ≤ D * K * (Real.exp (Real.pi * c / 4) * Real.exp (-(Real.pi * c / 4 * S)) +
          2 / (Real.pi * c / 4) * Real.exp (Real.pi * c / 4) *
            Real.exp (-(Real.pi * c / 4 * S))) :=
          mul_le_mul_of_nonneg_left (add_le_add h4 h3) hD0
      _ = _ := by ring
  have h0 : ((0 : w574215 g → ℂ), (0 : Fin g → ℂ)) ∈ s :=
    ⟨Metric.mem_ball_self (div_pos hc0 hN), Metric.mem_ball_self hR⟩
  have w022392 : Summable fun n => w401516 M ch τ n (0, 0) := by
    refine ((hE.mul_left (Real.exp (Real.pi * c / 4))).mul_left D).of_norm_bounded fun n => ?_
    refine (hnorm n _ h0).trans ?_
    exact mul_le_mul_of_nonneg_left (w618612 hk.le _) (Real.exp_pos _).le
  have w070144 : ∀ p ∈ s, HasFDerivAt (fun p => ∑' n, w401516 M ch τ n p)
      (∑' n, w401516 M ch τ n p • w521433 (w362851 M ch.1 n)) p := fun p hp =>
    hasFDerivAt_tsum_of_isPreconnected hV hsopen
      ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
      (fun n q _ => w925074 M ch τ n q) hbound h0 w022392 hp
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hsopen]
  refine ⟨fun p hp => (w070144 p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine (continuousOn_tsum (fun n => ?_) hV hbound).congr fun p hp => (w070144 p hp).fderiv
  exact (continuous_iff_continuousAt.2 fun p =>
    ((w925074 M ch τ n p).continuousAt.smul continuousAt_const)).continuousOn

theorem w049857 : w639254 := by
  intro g M τ hτ
  obtain ⟨c, hc0, hc⟩ := w678215 hτ.2
  have hN : (0 : ℝ) < 4 * ((Fintype.card (w574215 g) : ℝ) + 1) := by positivity
  have hε : 0 < c / (4 * ((Fintype.card (w574215 g) : ℝ) + 1)) := div_pos hc0 hN
  refine ⟨_, hε, fun t ht => w897480 hτ.1 hc0 hc ?_, fun ch => ?_⟩
  · rw [lt_div_iff₀ hN] at ht
    linarith
  have hF : (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
      w304546 M (w730529 τ p.1) p.2 ch) = fun p => ∑' n, w401516 M ch τ n p :=
    funext fun p => w630433 M ch τ p
  rw [hF]
  refine contDiffOn_of_locally_contDiffOn fun p _ => ⟨Set.univ ×ˢ Metric.ball 0 (‖p.2‖ + 1),
    isOpen_univ.prod Metric.isOpen_ball, ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩,
    (w460125 M ch hc0 hc (R := ‖p.2‖ + 1) (by positivity)).mono ?_⟩
  rintro q ⟨⟨h1, -⟩, -, h2⟩
  exact ⟨h1, h2⟩

end w439130.w611278
