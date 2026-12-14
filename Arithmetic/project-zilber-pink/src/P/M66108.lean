module

public import P.M38560

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology Metric

variable {g : ℕ}

private lemma w885829 (Y : Matrix (Fin g) (Fin g) ℝ) (hY : Y.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : Fin g → ℝ, l * ∑ j, x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have w713276 : (sphere (0 : Fin g → ℝ) 1).Nonempty := ⟨fun _ => 1, by simp⟩
  have hcont : Continuous fun x : Fin g → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]
    fun_prop
  obtain ⟨x₀, hx₀, w159613⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn w713276 hcont.continuousOn
  have w867179 : x₀ ≠ 0 := fun h => by simp [h] at hx₀
  have hm : 0 < x₀ ⬝ᵥ Y *ᵥ x₀ := by simpa using hY.dotProduct_mulVec_pos w867179
  set m := x₀ ⬝ᵥ Y *ᵥ x₀
  refine ⟨m / g, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hy : r⁻¹ • x ∈ sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, r, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ (r⁻¹ • x) ⬝ᵥ Y *ᵥ (r⁻¹ • x) := w159613 hy
  have h2 : (r⁻¹ • x) ⬝ᵥ Y *ᵥ (r⁻¹ • x) = r⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h3 : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := Finset.sum_le_sum fun j _ => by
          have := norm_le_pi_norm x j
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (x j), sq_abs (x j)]
      _ = g * r ^ 2 := by simp
  have hQ : m * r ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (sq_nonneg r)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul, mul_comm] at this
  calc m / g * ∑ j, x j ^ 2 ≤ m / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = m * r ^ 2 := by field_simp
    _ ≤ _ := hQ

private lemma w411600 (E : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    |x ⬝ᵥ E *ᵥ x| ≤ (∑ i, ∑ j, |E i j|) * ∑ k, x k ^ 2 := by
  have hx : ∀ i j, |x i * x j| ≤ ∑ k, x k ^ 2 := by
    intro i j
    have hi : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
      Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
    have hj : x j ^ 2 ≤ ∑ k, x k ^ 2 :=
      Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
    rw [abs_mul]
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), abs_nonneg (x i),
      abs_nonneg (x j)]
  calc |x ⬝ᵥ E *ᵥ x| = |∑ i, ∑ j, E i j * (x i * x j)| := by
        congr 1
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ i, ∑ j, |E i j| * ∑ k, x k ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx i j) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

private lemma w784961 {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} {μ₀ ν : ℂ} {l : ℝ}
    (hl : ∀ x : Fin g → ℝ, l * ∑ j, x j ^ 2 ≤ x ⬝ᵥ (τ₀ + μ₀ • Δ).map Complex.im *ᵥ x)
    (hν : ‖ν - μ₀‖ * ∑ i, ∑ j, ‖Δ i j‖ ≤ l / 2) (x : Fin g → ℝ) :
    l / 2 * ∑ j, x j ^ 2 ≤ x ⬝ᵥ (τ₀ + ν • Δ).map Complex.im *ᵥ x := by
  have e : (τ₀ + ν • Δ).map Complex.im =
      (τ₀ + μ₀ • Δ).map Complex.im + ((ν - μ₀) • Δ).map Complex.im := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_im,
      Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [e, add_mulVec, dotProduct_add]
  have hE := w411600 (((ν - μ₀) • Δ).map Complex.im) x
  have hS : ∑ i, ∑ j, |(((ν - μ₀) • Δ).map Complex.im) i j| ≤
      ‖ν - μ₀‖ * ∑ i, ∑ j, ‖Δ i j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact (abs_im_le_norm _).trans (norm_mul _ _).le
  have hsq : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_right (hS.trans hν) hsq
  nlinarith [abs_le.1 hE, hl x]

private lemma w785558 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (v : Fin g → ℂ) :
    (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
        2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ v)).re =
      -Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * Real.pi * ∑ j, u j * (v j).im := by
  simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, mul_re, mul_im]
  ring

private lemma w226076 {a B α n x : ℝ} (ha : 0 < a) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hx : x = n + α) :
    -a * x ^ 2 + B * |x| ≤ a / 2 + B ^ 2 / a - a / 4 * n ^ 2 := by
  have hx2 : n ^ 2 / 2 - 1 ≤ x ^ 2 := by
    subst hx
    nlinarith [sq_nonneg (n + 2 * α)]
  have key : a * (-a * x ^ 2 + B * |x|) ≤ a * (a / 2 + B ^ 2 / a - a / 4 * n ^ 2) := by
    have e : a * (a / 2 + B ^ 2 / a - a / 4 * n ^ 2) = a ^ 2 / 2 + B ^ 2 - a ^ 2 * n ^ 2 / 4 := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg a), sq_nonneg (a * |x| - B), sq_abs x]
  exact le_of_mul_le_mul_left key ha

private lemma w472313 {c : ℝ} (hc : 0 < c) (A : ℝ) :
    Summable fun n : ℤ => Real.exp (A - c * (n : ℝ) ^ 2) := by
  have hs := ((summable_jacobiTheta₂_term_iff 0 (I * ((c / Real.pi : ℝ) : ℂ))).mpr
    (by simp; positivity)).norm
  refine (hs.mul_left (Real.exp A)).congr fun n => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  congr 1
  simp
  field_simp
  ring

private lemma w430392 {h : ℤ → ℝ} (hs : Summable h) (h0 : ∀ n, 0 ≤ h n) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ j, h (n j)
  | 0 => Summable.of_finite
  | g + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine (hs.mul_of_nonneg (w430392 hs h0 g) (fun n => h0 n)
      fun n => Finset.prod_nonneg fun j _ => h0 (n j)).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private theorem w334012 (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (z₀ w : Fin g → ℂ) {μ₀ : ℂ}
    (h₀ : w137641 (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, w137641 (τ₀ + μ • Δ) ∧ ∀ c : w935068 g M,
      DifferentiableAt ℂ (fun ν => w304546 M (τ₀ + ν • Δ) (z₀ + ν • w) c) μ := by
  obtain ⟨l, hl, hY⟩ := w885829 _ h₀.2
  set S : ℝ := ∑ i, ∑ j, ‖Δ i j‖ with w677583
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  set ρ : ℝ := min 1 (l / (2 * (S + 1))) with hρ
  have w401770 : 0 < ρ := lt_min one_pos (by positivity)
  have w752278 : ∀ ν ∈ ball μ₀ ρ, ∀ x : Fin g → ℝ,
      l / 2 * ∑ j, x j ^ 2 ≤ x ⬝ᵥ (τ₀ + ν • Δ).map Complex.im *ᵥ x := by
    intro ν hν x
    refine w784961 hY ?_ x
    rw [mem_ball, dist_eq_norm] at hν
    have h1 : ‖ν - μ₀‖ ≤ l / (2 * (S + 1)) := hν.le.trans (min_le_right _ _)
    calc ‖ν - μ₀‖ * S ≤ l / (2 * (S + 1)) * (S + 1) :=
          mul_le_mul h1 (by linarith) hS0 (by positivity)
      _ = l / 2 := by field_simp
  have hsymm : ∀ ν : ℂ, (τ₀ + ν • Δ).IsSymm := by
    intro ν
    have e : τ₀ + ν • Δ = (τ₀ + μ₀ • Δ) + (ν - μ₀) • Δ := by
      rw [sub_smul]
      abel
    rw [e]
    exact h₀.1.add (hΔ.smul _)
  have w694745 : ∀ ν ∈ ball μ₀ ρ, w137641 (τ₀ + ν • Δ) := by
    intro ν hν
    refine ⟨hsymm ν, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, (hsymm ν).apply i j]
    · have hpos : 0 < ∑ j, x j ^ 2 := by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
        exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hj).symm)
          (Finset.single_le_sum
          (f := fun k => x k ^ 2) (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j))
      have := w752278 ν hν x
      simp only [star_trivial]
      nlinarith
  have hdiff : ∀ c : w935068 g M, DifferentiableOn ℂ
      (fun ν => w304546 M (τ₀ + ν • Δ) (z₀ + ν • w) c) (ball μ₀ ρ) := by
    intro c
    set u : (Fin g → ℤ) → Fin g → ℝ := fun n j => n j + ((c.1 j : ℕ) : ℝ) / M
    set F : (Fin g → ℤ) → ℂ → ℂ := fun n ν =>
      cexp (Real.pi * I * ((fun j => (u n j : ℂ)) ⬝ᵥ (τ₀ + ν • Δ) *ᵥ fun j => (u n j : ℂ)) +
        2 * Real.pi * I * ((fun j => (u n j : ℂ)) ⬝ᵥ
          fun j => (z₀ + ν • w) j + ((c.2 j : ℕ) : ℂ) / M)) with hF
    have hθ : (fun ν => w304546 M (τ₀ + ν • Δ) (z₀ + ν • w) c) =
        fun ν => ∑' n, F n ν := by
      funext ν
      unfold w304546
      congr 1
      funext n
      simp only [F, u]
      push_cast
      rfl
    have w995398 : ∀ n, Differentiable ℂ (F n) := fun n => by
      simp only [F, dotProduct, mulVec, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      fun_prop
    set K : ℝ := ∑ j, (‖z₀ j‖ + (‖μ₀‖ + 1) * ‖w j‖)
    set a : ℝ := Real.pi * (l / 2) with ha
    set B : ℝ := 2 * Real.pi * K with hB
    have ha0 : 0 < a := by positivity
    have hbound : ∀ n, ∀ ν ∈ ball μ₀ ρ,
        ‖F n ν‖ ≤ ∏ j, Real.exp (a / 2 + B ^ 2 / a - a / 4 * ((n j : ℤ) : ℝ) ^ 2) := by
      intro n ν hν
      have hν' : ‖ν‖ ≤ ‖μ₀‖ + 1 := by
        have := norm_sub_norm_le ν μ₀
        rw [mem_ball, dist_eq_norm] at hν
        linarith [min_le_left 1 (l / (2 * (S + 1)))]
      have w588651 : ∀ j, |((z₀ + ν • w) j + ((c.2 j : ℕ) : ℂ) / M).im| ≤ K := by
        intro j
        have e : ((z₀ + ν • w) j + ((c.2 j : ℕ) : ℂ) / M).im = (z₀ j).im + (ν * w j).im := by
          simp [div_eq_mul_inv]
        rw [e]
        calc |(z₀ j).im + (ν * w j).im| ≤ ‖z₀ j‖ + ‖ν‖ * ‖w j‖ := by
              refine (abs_add_le _ _).trans (add_le_add (abs_im_le_norm _) ?_)
              exact (abs_im_le_norm _).trans (norm_mul _ _).le
          _ ≤ ‖z₀ j‖ + (‖μ₀‖ + 1) * ‖w j‖ := by gcongr
          _ ≤ K := Finset.single_le_sum (f := fun j => ‖z₀ j‖ + (‖μ₀‖ + 1) * ‖w j‖)
              (fun i _ => by positivity) (Finset.mem_univ j)
      rw [hF, norm_exp, w785558, ← Real.exp_sum, Real.exp_le_exp]
      set v : Fin g → ℂ := fun j => (z₀ + ν • w) j + ((c.2 j : ℕ) : ℂ) / M
      have w745081 : ∀ j, -(u n j * (v j).im) ≤ K * |u n j| := fun j => by
        calc -(u n j * (v j).im) ≤ |u n j * (v j).im| := neg_le_abs _
          _ = |u n j| * |(v j).im| := abs_mul _ _
          _ ≤ |u n j| * K := mul_le_mul_of_nonneg_left (w588651 j) (abs_nonneg _)
          _ = K * |u n j| := mul_comm _ _
      have w721131 : ∀ j, -a * u n j ^ 2 + B * |u n j| ≤
          a / 2 + B ^ 2 / a - a / 4 * ((n j : ℤ) : ℝ) ^ 2 := fun j =>
        w226076 ha0 (by positivity)
          (div_le_one_of_le₀ (by exact_mod_cast (c.1 j).isLt.le) (Nat.cast_nonneg _)) rfl
      have h1 := mul_le_mul_of_nonneg_left (w752278 ν hν (u n)) Real.pi_pos.le
      have h2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => w745081 j)
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      calc -Real.pi * (u n ⬝ᵥ (τ₀ + ν • Δ).map Complex.im *ᵥ u n) -
            2 * Real.pi * ∑ j, u n j * (v j).im
          ≤ ∑ j, (-a * u n j ^ 2 + B * |u n j|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h2
            simp only [ha, hB]
            nlinarith
        _ ≤ _ := Finset.sum_le_sum fun j _ => w721131 j
    have hsum : Summable fun n : Fin g → ℤ =>
        ∏ j, Real.exp (a / 2 + B ^ 2 / a - a / 4 * ((n j : ℤ) : ℝ) ^ 2) :=
      w430392 (w472313 (by positivity) _)
        (fun _ => (Real.exp_pos _).le) g
    rw [hθ]
    exact differentiableOn_tsum_of_summable_norm hsum (fun n => (w995398 n).differentiableOn)
      isOpen_ball hbound
  filter_upwards [ball_mem_nhds μ₀ w401770] with ν hν
  exact ⟨w694745 ν hν, fun c => (hdiff c).differentiableAt (isOpen_ball.mem_nhds hν)⟩

private theorem w334431 {σ : Type} {x : ℂ → σ → ℂ} {μ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun ν => x ν i) μ) (P : MvPolynomial σ ℂ) :
    DifferentiableAt ℂ (fun ν => aeval (x ν) P) μ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx i)

private theorem w765149 (M : ℕ) {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm)
    (s₀ s₁ r₀ r₁ : ℂ) (z₀ w : Fin g → ℂ)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) {μ₀ : ℂ}
    (h₀ : w137641 (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, w137641 (τ₀ + μ • Δ) ∧ DifferentiableAt ℂ (fun ν => aeval
      (w011706 M (τ₀ + ν • Δ) (z₀ + ν • w) (s₀ + ν * s₁) (r₀ + ν * r₁)) P) μ := by
  filter_upwards [w334012 M hΔ z₀ w h₀,
    w334012 M hΔ 0 0 h₀] with μ hμ hμ'
  refine ⟨hμ.1, w334431 (fun i => ?_) P⟩
  rcases i with c | c
  · have := ((differentiableAt_const s₀).add ((differentiableAt_id).mul_const s₁)).mul (hμ'.2 c)
    simp only [smul_zero, add_zero] at this
    exact this
  · exact ((differentiableAt_const r₀).add ((differentiableAt_id).mul_const r₁)).mul (hμ.2 c)

private theorem w362516 {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (w242663 : τ₀.IsSymm)
    (hΔ : Δ.IsSymm) : Convex ℝ {μ : ℂ | w137641 (τ₀ + μ • Δ)} := by
  intro a ha b hb u v hu w573381 huv
  refine ⟨w242663.add (hΔ.smul _), ?_⟩
  have e : (τ₀ + (u • a + v • b) • Δ).map Complex.im =
      u • (τ₀ + a • Δ).map Complex.im + v • (τ₀ + b • Δ).map Complex.im := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re]
    linear_combination (-(τ₀ i j).im) * huv
  rw [e]
  rcases hu.eq_or_lt with rfl | hu'
  · rw [zero_add] at huv
    subst huv
    simpa using hb.2
  · exact (ha.2.smul hu').add_posSemidef (hb.2.posSemidef.smul w573381)

private theorem w869520 : w137641 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

@[expose] public section

theorem w225577 : w454185 := by
  intro g M _
  have hmem : ∀ {s r : ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ}, w137641 τ →
      w011706 M τ z s r ∈ w399290 g M := fun {s r τ z} hτ => ⟨τ, hτ, z, s, r, rfl⟩
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) ∈
        w211493 g M := htop ▸ Submodule.mem_top
    simp only [w211493, mem_vanishingIdeal_iff] at h1
    simpa using h1 _ (hmem (s := 0) (r := 0) (z := 0) w869520)
  · rw [or_iff_not_imp_left]
    intro hP
    simp only [w211493, mem_vanishingIdeal_iff, not_forall] at hP hPQ ⊢
    obtain ⟨x₁, ⟨τ₁, hτ₁, z₁, s₁, r₁, rfl⟩, hx₁⟩ := hP
    rintro x ⟨τ, hτ, z, s, r, rfl⟩
    have hΔ : (τ - τ₁).IsSymm := hτ.1.sub hτ₁.1
    let L : ℂ → w935068 g M ⊕ w935068 g M → ℂ := fun ν =>
      w011706 M (τ₁ + ν • (τ - τ₁)) (z₁ + ν • (z - z₁)) (s₁ + ν * (s - s₁))
        (r₁ + ν * (r - r₁))
    let D : Set ℂ := {μ | w137641 (τ₁ + μ • (τ - τ₁))}
    have hL : ∀ (R : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) μ, μ ∈ D →
        ∀ᶠ ν in 𝓝 μ, ν ∈ D ∧ DifferentiableAt ℂ (fun ν => aeval (L ν) R) ν :=
      fun R μ h => w765149 M hΔ s₁ (s - s₁) r₁ (r - r₁) z₁ (z - z₁) R h
    have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun μ h => (hL Q μ h).mono fun _ h => h.1
    have w655617 : DifferentiableOn ℂ (fun ν => aeval (L ν) Q) D :=
      fun μ h => (hL Q μ h).self_of_nhds.2.differentiableWithinAt
    have h0 : (0 : ℂ) ∈ D := by simpa [D] using hτ₁
    have h1 : (1 : ℂ) ∈ D := by simpa [D] using hτ
    have w000881 : (fun ν => aeval (L ν) Q) =ᶠ[𝓝 0] 0 := by
      have w713276 : ∀ᶠ ν in 𝓝 (0 : ℂ), aeval (L ν) P ≠ 0 :=
        (hL P 0 h0).self_of_nhds.2.continuousAt.eventually_ne
          (by simpa [L, w011706] using hx₁)
      filter_upwards [w713276, hD.mem_nhds h0] with ν hν w000559
      have h := hPQ (L ν) (hmem w000559)
      rw [map_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hν
    have h := (w655617.analyticOnNhd hD).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (w362516 hτ₁.1 hΔ).isPreconnected h0 w000881 h1
    simpa [L, w011706] using h

end

end w439130.w611278
