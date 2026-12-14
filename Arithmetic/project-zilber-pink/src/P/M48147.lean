module
public import P.M78757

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

private def w990283 (M : ℕ) (a : Fin g → Fin M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => n j + ((a j : ℕ) : ℝ) / M

private def w178543 (M : ℕ) (c : w935068 g M) (X : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) : ℂ :=
  Real.pi * I * ((fun j => (w990283 M c.1 n j : ℂ)) ⬝ᵥ X *ᵥ
      fun j => (w990283 M c.1 n j : ℂ)) +
    2 * Real.pi * I * ((fun j => (w990283 M c.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ))

private lemma w012759 (M : ℕ) (X : Matrix (Fin g) (Fin g) ℂ)
    (c : w935068 g M) :
    w667951 M X c = ∑' n, cexp (w178543 M c X n) := by
  refine tsum_congr fun n => ?_
  simp only [w178543, w990283, Pi.zero_apply, zero_add]
  push_cast
  rfl

private lemma w084414 (M : ℕ) (c : w935068 g M)
    (X : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖cexp (w178543 M c X n)‖ = Real.exp (-(Real.pi *
      ((fun j => (w990283 M c.1 n j : ℂ)) ⬝ᵥ X *ᵥ
        fun j => (w990283 M c.1 n j : ℂ)).im)) := by
  have hB : ((fun j => (w990283 M c.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ)) =
      ((w990283 M c.1 n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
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
      w178543 M c τ n + w948217 (w990283 M c.1 n) t := by
  have hL : w948217 (w990283 M c.1 n) t = ∑ p, t p * (Real.pi * I *
      ((fun j => (w990283 M c.1 n j : ℂ)) ⬝ᵥ w629181 p *ᵥ
        fun j => (w990283 M c.1 n j : ℂ))) := by
    simp only [w948217, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hL, w178543, w178543, w791231, mul_add, Finset.mul_sum]
  have : ∀ p, (Real.pi : ℂ) * I * (t p * ((fun j => (w990283 M c.1 n j : ℂ)) ⬝ᵥ
      w629181 p *ᵥ fun j => (w990283 M c.1 n j : ℂ))) =
      t p * (Real.pi * I * ((fun j => (w990283 M c.1 n j : ℂ)) ⬝ᵥ w629181 p *ᵥ
        fun j => (w990283 M c.1 n j : ℂ))) := fun p => by ring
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


private lemma w560846 {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) :
    (1 + y) ^ 3 ≤ 27 / r ^ 3 * Real.exp r * Real.exp (r * y) := by
  have h1 : r * (1 + y) / 3 ≤ Real.exp (r * (1 + y) / 3) := by
    linarith [Real.add_one_le_exp (r * (1 + y) / 3)]
  have h2 : (r * (1 + y) / 3) ^ 3 ≤ Real.exp r * Real.exp (r * y) := by
    calc (r * (1 + y) / 3) ^ 3 ≤ Real.exp (r * (1 + y) / 3) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
      _ = Real.exp r * Real.exp (r * y) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  calc (1 + y) ^ 3 = 27 / r ^ 3 * (r * (1 + y) / 3) ^ 3 := by
        field_simp
        ring
    _ ≤ 27 / r ^ 3 * (Real.exp r * Real.exp (r * y)) := by gcongr
    _ = _ := by ring

private lemma w114924 {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {s : Set E} (hs : IsOpen s)
    (hs' : IsPreconnected s) {φ : ι → E → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {b : ι → ℝ}
    (hφ : ∀ n t, HasFDerivAt (φ n) (φ n t • ℓ n) t) (hb : ∀ n, ∀ t ∈ s, ‖φ n t‖ ≤ b n)
    (w055743 : ∀ n, 0 ≤ b n) {v : ι → V} (w573381 : Summable fun n => b n * (1 + ‖ℓ n‖) * ‖v n‖)
    {t : E} (ht : t ∈ s) :
    HasFDerivAt (fun t => ∑' n, φ n t • v n) (∑' n, φ n t • (ℓ n).smulRight (v n)) t := by
  have hd : ∀ n t, HasFDerivAt (fun t => φ n t • v n) (φ n t • (ℓ n).smulRight (v n)) t := by
    intro n t
    convert (hφ n t).smul_const (v n) using 1
    ext h
    simp [smul_smul]
  refine hasFDerivAt_tsum_of_isPreconnected (u := fun n => b n * (1 + ‖ℓ n‖) * ‖v n‖) w573381 hs hs'
    (fun n t _ => hd n t) (fun n t ht => ?_) ht ?_ ht
  · rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, mul_assoc]
    exact mul_le_mul (hb n t ht)
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (ℓ n)]) (norm_nonneg _))
      (by positivity) (w055743 n)
  · refine w573381.of_norm_bounded fun n => ?_
    rw [norm_smul]
    have h1 : b n ≤ b n * (1 + ‖ℓ n‖) :=
      le_mul_of_one_le_right (w055743 n) (by linarith [norm_nonneg (ℓ n)])
    exact mul_le_mul_of_nonneg_right ((hb n t ht).trans h1) (norm_nonneg _)

private lemma w996757 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} (hs : IsOpen s) (hs' : IsPreconnected s) {φ : ι → E → ℂ}
    {ℓ : ι → E →L[ℂ] ℂ} {b : ι → ℝ} (hφ : ∀ n t, HasFDerivAt (φ n) (φ n t • ℓ n) t)
    (hb : ∀ n, ∀ t ∈ s, ‖φ n t‖ ≤ b n) (w055743 : ∀ n, 0 ≤ b n) (k : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (v : ι → V),
      Summable (fun n => b n * (1 + ‖ℓ n‖) ^ (k + 1) * ‖v n‖) →
      ContDiffOn ℂ k (fun t => ∑' n, φ n t • v n) s := by
  induction k with
  | zero =>
    intro V _ _ _ v w573381
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (w114924 hs hs' hφ hb w055743 (by simpa using w573381)
      ht).continuousAt.continuousWithinAt
  | succ k ih =>
    intro V _ _ _ v w573381
    have hv1 : Summable fun n => b n * (1 + ‖ℓ n‖) * ‖v n‖ := by
      refine w573381.of_nonneg_of_le
        (fun n => mul_nonneg (mul_nonneg (w055743 n) (by positivity)) (norm_nonneg _)) fun n => ?_
      have h : 1 + ‖ℓ n‖ ≤ (1 + ‖ℓ n‖) ^ (k + 1 + 1) :=
        le_self_pow₀ (by linarith [norm_nonneg (ℓ n)]) (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (w055743 n)) (norm_nonneg _)
    have hD := fun t (ht : t ∈ s) => w114924 hs hs' hφ hb w055743 hv1 ht
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih (fun n => (ℓ n).smulRight (v n)) ?_).congr fun t ht => (hD t ht).fderiv
    refine w573381.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (w055743 n) (by positivity)) (norm_nonneg _)) fun n => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc b n * (1 + ‖ℓ n‖) ^ (k + 1) * (‖ℓ n‖ * ‖v n‖)
        ≤ b n * (1 + ‖ℓ n‖) ^ (k + 1) * ((1 + ‖ℓ n‖) * ‖v n‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (ℓ n)]) (norm_nonneg _))
            (mul_nonneg (w055743 n) (by positivity))
      _ = _ := by ring

private lemma w605894 (τ : Matrix (Fin g) (Fin g) ℂ) (t : w574215 g → ℂ)
    (p : w574215 g) (r : ℂ) :
    w730529 τ t + r • w629181 p = w730529 τ (t + r • Pi.single p 1) := by
  classical
  simp only [w730529, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
    add_assoc]
  congr 2
  simp [Pi.single_apply, ite_smul]

theorem w870829 : w436434 := by
  intro g M τ hτ
  obtain ⟨c, hc0, hc⟩ := w678215 hτ.2
  have hN : (0 : ℝ) < 4 * ((Fintype.card (w574215 g) : ℝ) + 1) := by positivity
  have w740289 : ∀ t : w574215 g → ℂ,
      t ∈ Metric.ball (0 : w574215 g → ℂ) (c / (4 * ((Fintype.card (w574215 g) : ℝ) + 1))) →
      4 * ((Fintype.card (w574215 g) : ℝ) + 1) * ‖t‖ ≤ c := fun t ht => by
    rw [mem_ball_zero_iff, lt_div_iff₀ hN] at ht
    linarith
  have hε : 0 < c / (4 * ((Fintype.card (w574215 g) : ℝ) + 1)) := div_pos hc0 hN
  refine ⟨_, hε, fun t ht => w897480 hτ.1 hc0 hc (w740289 t (mem_ball_zero_iff.2 ht)),
    fun f => ?_⟩
  set s := Metric.ball (0 : w574215 g → ℂ) (c / (4 * ((Fintype.card (w574215 g) : ℝ) + 1)))
    with hs
  have hr : 0 < Real.pi * c / 4 := by positivity
  have hderiv : ∀ (ch : w935068 g M) n t,
      HasFDerivAt (fun t => cexp (w178543 M ch (w730529 τ t) n))
        (cexp (w178543 M ch (w730529 τ t) n) •
          w948217 (w990283 M ch.1 n))
        t := by
    intro ch n t
    simp only [w300913]
    exact ((w948217 _).hasFDerivAt.const_add _).cexp
  have hnorm : ∀ (ch : w935068 g M) n, ∀ t ∈ s,
      ‖cexp (w178543 M ch (w730529 τ t) n)‖ ≤
        Real.exp (-(Real.pi * c / 2 * (∑ j, |w990283 M ch.1 n j|) ^ 2)) := by
    intro ch n t ht
    rw [w084414, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left
      (w281344 hc (w740289 t ht) (w990283 M ch.1 n)) Real.pi_pos.le
    linarith
  have hsum : ∀ ch : w935068 g M, Summable fun n : Fin g → ℤ =>
      Real.exp (-(Real.pi * c / 2 * (∑ j, |w990283 M ch.1 n j|) ^ 2)) *
        (1 + ‖w948217 (w990283 M ch.1 n)‖) ^ (2 + 1) * ‖(1 : ℂ)‖ := by
    intro ch
    have w671926 : (0 : ℝ) ≤ (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi) := by positivity
    have hK : (0 : ℝ) ≤ (1 + (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi)) ^ 3 *
        (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4)) := by positivity
    have hU : Summable fun n : Fin g → ℤ =>
        Real.exp (-(Real.pi * c / 4 * ∑ j, |w990283 M ch.1 n j|)) :=
      w110301 hr _
    refine (hU.mul_left ((1 + (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi)) ^ 3 *
      (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4)) *
        Real.exp (Real.pi * c / 4))).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hS : 0 ≤ ∑ j, |w990283 M ch.1 n j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hL := w202066 (w990283 M ch.1 n)
    have hA : 1 + ‖w948217 (w990283 M ch.1 n)‖ ≤
        (1 + (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi)) *
          (1 + (∑ j, |w990283 M ch.1 n j|) ^ 2) := by
      nlinarith [sq_nonneg (∑ j, |w990283 M ch.1 n j|)]
    have hP := w560846 hr (sq_nonneg (∑ j, |w990283 M ch.1 n j|))
    have hE := w618612 hr.le (∑ j, |w990283 M ch.1 n j|)
    have hb : Real.exp (-(Real.pi * c / 2 * (∑ j, |w990283 M ch.1 n j|) ^ 2)) *
        Real.exp (Real.pi * c / 4 * (∑ j, |w990283 M ch.1 n j|) ^ 2) =
        Real.exp (-(Real.pi * c / 4 * (∑ j, |w990283 M ch.1 n j|) ^ 2)) := by
      rw [← Real.exp_add]
      ring_nf
    have hpos := Real.exp_pos (-(Real.pi * c / 2 * (∑ j, |w990283 M ch.1 n j|) ^ 2))
    rw [norm_one, mul_one, show (2 : ℕ) + 1 = 3 from rfl]
    calc Real.exp (-(Real.pi * c / 2 * (∑ j, |w990283 M ch.1 n j|) ^ 2)) *
          (1 + ‖w948217 (w990283 M ch.1 n)‖) ^ 3
        ≤ Real.exp (-(Real.pi * c / 2 * (∑ j, |w990283 M ch.1 n j|) ^ 2)) *
          ((1 + (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi)) ^ 3 *
            (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4) *
              Real.exp (Real.pi * c / 4 * (∑ j, |w990283 M ch.1 n j|) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hpos.le
          refine (pow_le_pow_left₀ (by positivity) hA 3).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (1 + (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi)) ^ 3 *
            (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4)) *
            Real.exp (-(Real.pi * c / 4 * (∑ j, |w990283 M ch.1 n j|) ^ 2)) := by
          rw [← hb]
          ring
      _ ≤ (1 + (Fintype.card (w574215 g) : ℝ) * (2 * Real.pi)) ^ 3 *
            (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4)) *
            (Real.exp (Real.pi * c / 4) *
              Real.exp (-(Real.pi * c / 4 * ∑ j, |w990283 M ch.1 n j|))) :=
          mul_le_mul_of_nonneg_left hE hK
      _ = _ := by ring
  have w221389 : ∀ ch : w935068 g M,
      ContDiffOn ℂ 2 (fun t => w667951 M (w730529 τ t) ch) s := by
    intro ch
    have h := w996757 Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (hderiv ch) (hnorm ch) (fun n => (Real.exp_pos _).le) 2 (fun _ => (1 : ℂ)) (hsum ch)
    rw [Nat.cast_ofNat] at h
    refine h.congr fun t _ => ?_
    simp only [smul_eq_mul, mul_one]
    exact w012759 M _ ch
  have hdiff : ∀ (ch : w935068 g M), ∀ t ∈ s,
      DifferentiableAt ℂ (fun t => w667951 M (w730529 τ t) ch) t := fun ch t ht =>
    ((w221389 ch).differentiableOn (by norm_num) t ht).differentiableAt
      (Metric.isOpen_ball.mem_nhds ht)
  have hD : ∀ (ch : w935068 g M) (p : w574215 g), ∀ t ∈ s,
      w424508 M (w730529 τ t) ch p =
        fderiv ℂ (fun t => w667951 M (w730529 τ t) ch) t (Pi.single p 1) /
          (2 * Real.pi * I) := by
    intro ch p t ht
    unfold w424508
    congr 1
    have hγ : HasDerivAt (fun r : ℂ => t + r • (Pi.single p 1 : w574215 g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
        (Pi.single p 1 : w574215 g → ℂ)).const_add t
    have h := (hdiff ch t ht).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hγ (by simp)
    simp only [Function.comp_def, ← w605894] at h
    exact h.deriv
  have hentry : ∀ (ch : w935068 g M) (p : w574215 g),
      ContDiffOn ℂ 1 (fun t => w424508 M (w730529 τ t) ch p) s := by
    intro ch p
    have h := (((w221389 ch).fderiv_of_isOpen (m := 1) Metric.isOpen_ball (by norm_num)).clm_apply
      (contDiffOn_const (c := (Pi.single p 1 : w574215 g → ℂ)))).div_const
        (2 * (Real.pi : ℂ) * I)
    exact h.congr fun t ht => hD ch p t ht
  have hθ : ∀ ch : w935068 g M,
      ContDiffOn ℂ 1 (fun t => w667951 M (w730529 τ t) ch) s :=
    fun ch => (w221389 ch).of_le (by norm_num)
  unfold w593078
  simp only [Matrix.det_apply, Units.smul_def]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.const_smul _ (contDiffOn_prod fun i _ => ?_)
  rcases i with _ | p
  · simpa using hθ (f (σ none))
  · simpa using hentry (f (σ (some p))) p

end w439130.w611278
