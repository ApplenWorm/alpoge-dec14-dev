module
public import P.M13323

noncomputable section

namespace w439130.w611278

open Complex Matrix Real

variable {g : ℕ}

private lemma w402575 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have w220781 := w402575 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) w220781 (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma w371924 {lam C : ℝ} (w605702 : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos w605702 pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 w605702.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg w605702.le (sq_nonneg a)]

private lemma w885829 (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, w159613⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := w159613 hxS
  have w269974 : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := w269974.symm

private def w528836 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  cexp (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma w367824 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma w749908 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (w911481 : 2 * π * R ≤ C) (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖w528836 τ u b z‖ ≤ ∏ j, Real.exp (-(π * lam) * u j ^ 2 + C * |u j|) := by
  rw [w528836, Complex.norm_exp, w367824, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have w220495 : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => w220495 j
  have h2 : (2 * π * R) * ∑ j, |u j| ≤ C * ∑ j, |u j| :=
    mul_le_mul_of_nonneg_right w911481 (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [pi_pos]

private lemma w997505 (E : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    |x ⬝ᵥ E *ᵥ x| ≤ (∑ i, ∑ j, |E i j|) * ∑ k, x k ^ 2 := by
  have hsq : ∀ i, x i ^ 2 ≤ ∑ k, x k ^ 2 := fun i =>
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
  have hx : ∀ i j, |x i| * |x j| ≤ ∑ k, x k ^ 2 := fun i j => by
    nlinarith [hsq i, hsq j, sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
  have hL : x ⬝ᵥ E *ᵥ x = ∑ i, ∑ j, x i * (E i j * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hL, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  calc |x i| * (|E i j| * |x j|) = |E i j| * (|x i| * |x j|) := by ring
    _ ≤ |E i j| * ∑ k, x k ^ 2 := mul_le_mul_of_nonneg_left (hx i j) (abs_nonneg _)

private lemma w231639 (τ Δ : Matrix (Fin g) (Fin g) ℂ) {t₀ : ℂ} {lam : ℝ}
    (w605702 : 0 < lam)
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ (τ + t₀ • Δ).map Complex.im *ᵥ x) :
    ∀ t ∈ Metric.ball t₀ (lam / (2 * (∑ i, ∑ j, ‖Δ i j‖ + 1))), ∀ x : Fin g → ℝ,
      lam / 2 * ∑ j, x j ^ 2 ≤ x ⬝ᵥ (τ + t • Δ).map Complex.im *ᵥ x := by
  intro t ht x
  set K := ∑ i, ∑ j, ‖Δ i j‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hsplit : (τ + t • Δ).map Complex.im =
      (τ + t₀ • Δ).map Complex.im + ((t - t₀) • Δ).map Complex.im := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_im,
      Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [hsplit, add_mulVec, dotProduct_add]
  have hE := w997505 (((t - t₀) • Δ).map Complex.im) x
  have w152082 : ∑ i, ∑ j, |(((t - t₀) • Δ).map Complex.im) i j| ≤ ‖t - t₀‖ * K := by
    rw [hK, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact (abs_im_le_norm _).trans (norm_mul _ _).le
  have hdist : ‖t - t₀‖ < lam / (2 * (K + 1)) := by
    rw [Metric.mem_ball, dist_eq_norm] at ht
    exact ht
  have w790760 : lam / (2 * (K + 1)) * K ≤ lam / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have w858620 : ‖t - t₀‖ * K ≤ lam / 2 :=
    (mul_le_mul_of_nonneg_right hdist.le hK0).trans w790760
  have hS : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (w152082.trans w858620) hS
  have h2 := neg_abs_le (x ⬝ᵥ ((t - t₀) • Δ).map Complex.im *ᵥ x)
  linarith [hq x]

private lemma w874711 (τ Δ : Matrix (Fin g) (Fin g) ℂ)
    (u b : Fin g → ℝ) : Differentiable ℂ fun t : ℂ => w528836 (τ + t • Δ) u b 0 := by
  simp only [w528836, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  fun_prop

public theorem w894731 : w825732 := by
  intro g M c τ Δ _ t₀ ht₀
  obtain ⟨lam, w605702, hq⟩ := w885829 _ ht₀.2
  set δ := lam / (2 * (∑ i, ∑ j, ‖Δ i j‖ + 1))
  have w522544 : 0 < δ := by
    have : 0 ≤ ∑ i, ∑ j, ‖Δ i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    positivity
  have hq' := w231639 τ Δ w605702 hq
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hθ : (fun t : ℂ => w667951 M (τ + t • Δ) c) =
      fun t => ∑' n, w528836 (τ + t • Δ) (idx n) shift 0 := by
    funext t
    simp only [w667951, w304546, w528836, idx, shift]
    push_cast
    rfl
  have w728137 : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-(π * (lam / 2)) * idx n j ^ 2 + 0 * |idx n j|) :=
    w402575 g
      (fun j k => Real.exp (-(π * (lam / 2)) * ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
        0 * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|))
      (fun _ _ => (Real.exp_pos _).le)
      fun j => w371924 (mul_pos pi_pos (half_pos w605702)) le_rfl _
  have hball : DifferentiableOn ℂ
      (fun t => ∑' n, w528836 (τ + t • Δ) (idx n) shift 0) (Metric.ball t₀ δ) :=
    differentiableOn_tsum_of_summable_norm w728137
      (fun n => (w874711 τ Δ (idx n) shift).differentiableOn)
      Metric.isOpen_ball fun n t ht =>
        w749908 (R := 0) (τ + t • Δ) (hq' t ht) (by simp) (idx n) shift 0 (by simp)
  rw [hθ]
  have hnhds : Metric.ball t₀ δ ∈ nhds t₀ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self w522544)
  exact (hball.differentiableAt hnhds).differentiableWithinAt

end w439130.w611278
