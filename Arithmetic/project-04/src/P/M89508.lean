module
public import P.M24649

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

def w708874 (t : w574215 g → ℂ) : Matrix (Fin g) (Fin g) ℂ := ∑ p, t p • w629181 p

theorem w412351 (t : w574215 g → ℂ) (i j : Fin g) :
    w708874 t i j =
      (if h : i ≤ j then t ⟨(i, j), h⟩ else 0) + (if h : j ≤ i then t ⟨(j, i), h⟩ else 0) := by
  have key : ∀ i j : Fin g, (∑ p : w574215 g, t p * if p.1.1 = i ∧ p.1.2 = j then 1 else 0) =
      if h : i ≤ j then t ⟨(i, j), h⟩ else 0 := by
    intro i j
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨(i, j), h⟩]
      · simp
      · intro p hp
        split_ifs with hc
        · exact absurd (Subtype.ext (Prod.ext hc.1 hc.2)) hp
        · rw [mul_zero]
    · refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hc
      · exact (h (by rw [← hc.1, ← hc.2]; exact p.2)).elim
      · rw [mul_zero]
  have w415429 : ∀ i j : Fin g, (∑ p : w574215 g, t p * if p.1.2 = i ∧ p.1.1 = j then 1 else 0) =
      if h : j ≤ i then t ⟨(j, i), h⟩ else 0 := by
    intro i j
    rw [← key j i]
    exact Finset.sum_congr rfl fun p _ => congrArg (t p * ·) (if_congr and_comm rfl rfl)
  rw [← key, ← w415429]
  simp only [w708874, Matrix.sum_apply, Matrix.smul_apply, w629181, Matrix.add_apply, Matrix.single,
    Matrix.of_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]

theorem w047290 (t : w574215 g → ℂ) : (w708874 t).IsSymm :=
  IsSymm.ext fun i j => by rw [w412351, w412351, add_comm]

theorem w734990 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) : ∃ t, w708874 t = τ := by
  refine ⟨fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.2 / 2 else τ p.1.1 p.1.2, ?_⟩
  ext i j
  rw [w412351]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le.2 h, h.ne]
  · simp only [le_refl, dite_true, ite_true]
    ring
  · simp [h.le, not_le.2 h, h.ne, hτ.apply i j]

theorem w935305 : Function.Injective (w708874 (g := g)) := by
  intro t t' h
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' := congrArg (fun A : Matrix (Fin g) (Fin g) ℂ => A i j) h
  simp only [w412351] at hij'
  have hle : i ≤ j := hij
  rcases hle.eq_or_lt with heq | hlt
  · subst heq
    simp only [le_refl, dite_true] at hij'
    linear_combination hij' / 2
  · simpa [hlt.le, not_le.2 hlt] using hij'

theorem w888679 (t : w574215 g → ℂ) (x : Fin g → ℂ) :
    x ⬝ᵥ w708874 t *ᵥ x = ∑ p, t p * (2 * (x p.1.1 * x p.1.2)) := by
  simp only [w708874, Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    w443450, smul_eq_mul]

theorem w804830 (t : w574215 g → ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (w708874 t).map Complex.im *ᵥ x = ∑ p, (t p).im * (2 * (x p.1.1 * x p.1.2)) := by
  have h1 : x ⬝ᵥ (w708874 t).map Complex.im *ᵥ x =
      ((fun j => (x j : ℂ)) ⬝ᵥ w708874 t *ᵥ fun j => (x j : ℂ)).im := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  rw [h1, w888679, Complex.im_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : (2 * ((x p.1.1 : ℂ) * x p.1.2)) = ((2 * (x p.1.1 * x p.1.2) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

theorem w349358 (t : w574215 g → ℂ) :
    w137641 (w708874 t) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ p, (t p).im * (2 * (x p.1.1 * x p.1.2)) := by
  refine ⟨fun h x hx => ?_, fun h => ⟨w047290 t, ?_⟩⟩
  · rw [← w804830]
    simpa using h.2.dotProduct_mulVec_pos hx
  · refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_
    · simp only [map_apply, star_trivial]
      rw [(w047290 t).apply i j]
    · simpa [w804830] using h x hx

private theorem w273600 {x : Fin g → ℝ} (hx : x ≠ 0) : 0 < ∑ j, x j ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj' : 0 < x j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
  exact hj'.trans_le (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))

theorem w779041 : IsOpen {t : w574215 g → ℂ | w137641 (w708874 t)} := by
  rw [Metric.isOpen_iff]
  intro t₀ ht₀
  obtain ⟨δ, hδ, hY⟩ := (show w137641 (w708874 t₀) from ht₀).w396860
  set N : ℝ := (Fintype.card (w574215 g) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set ε := δ / (2 * (N + 1))
  have hε : 0 < ε := by positivity
  have w127254 : 2 * N * ε < δ := by
    have : 2 * N * ε = δ * (N / (N + 1)) := by simp only [ε]; field_simp
    rw [this]
    have : N / (N + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  refine ⟨ε, hε, fun t ht => ?_⟩
  show w137641 (w708874 t)
  rw [w349358]
  intro x hx
  have hS := w273600 hx
  set S := ∑ j, x j ^ 2
  have h₀ : δ * S ≤ ∑ p, (t₀ p).im * (2 * (x p.1.1 * x p.1.2)) := by
    rw [← w804830]
    exact hY x
  have hdist : ‖t - t₀‖ < ε := by simpa [dist_eq_norm] using ht
  have hdiff : |∑ p, (t p).im * (2 * (x p.1.1 * x p.1.2)) - ∑ p, (t₀ p).im * (2 * (x p.1.1 * x p.1.2))| ≤
      N * (ε * (2 * S)) := by
    have w220495 : ∀ p : w574215 g,
        |(t p).im * (2 * (x p.1.1 * x p.1.2)) - (t₀ p).im * (2 * (x p.1.1 * x p.1.2))| ≤ ε * (2 * S) := by
      intro p
      have w588651 : |(t p).im - (t₀ p).im| ≤ ε := by
        rw [← Complex.sub_im]
        exact ((abs_im_le_norm _).trans (norm_le_pi_norm (t - t₀) p)).trans hdist.le
      have hxx : |x p.1.1 * x p.1.2| ≤ S := by
        rw [abs_mul]
        exact w907570 x p.1.1 p.1.2
      rw [← sub_mul, abs_mul, abs_mul, abs_two]
      gcongr
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ p, |(t p).im * (2 * (x p.1.1 * x p.1.2)) - (t₀ p).im * (2 * (x p.1.1 * x p.1.2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : w574215 g, ε * (2 * S) := Finset.sum_le_sum fun p _ => w220495 p
      _ = N * (ε * (2 * S)) := by simp [N]
  have hlt : N * (ε * (2 * S)) < δ * S := by nlinarith
  have := neg_abs_le (∑ p, (t p).im * (2 * (x p.1.1 * x p.1.2)) - ∑ p, (t₀ p).im * (2 * (x p.1.1 * x p.1.2)))
  nlinarith

theorem w947913 : Convex ℝ {t : w574215 g → ℂ | w137641 (w708874 t)} := by
  intro t₁ h₁ t₂ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
  rw [w349358] at h₁ h₂ ⊢
  intro x hx
  have hsum : ∑ p, ((a • t₁ + b • t₂) p).im * (2 * (x p.1.1 * x p.1.2)) =
      a * ∑ p, (t₁ p).im * (2 * (x p.1.1 * x p.1.2)) + b * ∑ p, (t₂ p).im * (2 * (x p.1.1 * x p.1.2)) := by
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul,
      Complex.im_ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsum]
  have A := h₁ x hx
  have B := h₂ x hx
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' A) (mul_nonneg hb B.le)

theorem w208607 : {t : w574215 g → ℂ | w137641 (w708874 t)}.Nonempty := by
  obtain ⟨t, ht⟩ := w734990 (isSymm_one.smul I : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).IsSymm)
  refine ⟨t, ?_⟩
  show w137641 (w708874 t)
  rw [ht]
  refine ⟨isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  rw [h1]
  exact PosDef.one

section w763851

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem w880595 {r x : ℝ} (hr : 0 < r) : x ≤ r⁻¹ * Real.exp (r * x) := by
  rw [inv_mul_eq_div, le_div_iff₀ hr]
  nlinarith [Real.add_one_le_exp (r * x)]

private theorem w673366 {F : Type} [NormedAddCommGroup F] (ℓ : ι → E →L[ℂ] ℂ) (c : ι → F)
    (x : E) {r : ℝ} (hr : 0 < r) (h : Summable fun i => ‖c i‖ * Real.exp ((ℓ i x).re + r * ‖ℓ i‖)) :
    Summable fun i => ‖c i‖ * ‖ℓ i‖ * Real.exp ((ℓ i x).re + r / 2 * ‖ℓ i‖) := by
  refine (h.mul_left (r / 2)⁻¹).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  have h1 := w880595 (x := ‖ℓ i‖) (by positivity : (0 : ℝ) < r / 2)
  calc ‖c i‖ * ‖ℓ i‖ * Real.exp ((ℓ i x).re + r / 2 * ‖ℓ i‖) ≤
        ‖c i‖ * ((r / 2)⁻¹ * Real.exp (r / 2 * ‖ℓ i‖)) * Real.exp ((ℓ i x).re + r / 2 * ‖ℓ i‖) := by gcongr
    _ = (r / 2)⁻¹ * ‖c i‖ * (Real.exp (r / 2 * ‖ℓ i‖) * Real.exp ((ℓ i x).re + r / 2 * ‖ℓ i‖)) := by ring
    _ = (r / 2)⁻¹ * (‖c i‖ * Real.exp ((ℓ i x).re + r * ‖ℓ i‖)) := by
      rw [← Real.exp_add, show r / 2 * ‖ℓ i‖ + ((ℓ i x).re + r / 2 * ‖ℓ i‖) = (ℓ i x).re + r * ‖ℓ i‖ by ring]
      ring

private theorem w235843 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (ℓ : ι → E →L[ℂ] ℂ) (c : ι → F) {x₀ : E} {r : ℝ} (hr : 0 < r)
    (h : Summable fun i => ‖c i‖ * Real.exp ((ℓ i x₀).re + r * ‖ℓ i‖)) :
    HasFDerivAt (fun x => ∑' i, exp (ℓ i x) • c i) (∑' i, exp (ℓ i x₀) • (ℓ i).smulRight (c i)) x₀ := by
  have w367731 : (0 : ℝ) < r / 2 := by positivity
  refine hasFDerivAt_tsum_of_isPreconnected (f := fun i x => exp (ℓ i x) • c i)
    (f' := fun i x => exp (ℓ i x) • (ℓ i).smulRight (c i)) (w673366 ℓ c x₀ hr h)
    Metric.isOpen_ball (convex_ball x₀ (r / 2)).isPreconnected (fun i x _ => ?_) (fun i x hx => ?_)
    (Metric.mem_ball_self w367731) ?_ (Metric.mem_ball_self w367731)
  · have := (((ℓ i).hasFDerivAt (x := x)).cexp).smul_const (c i)
    convert this using 1
    ext v
    simp [smul_smul]
  · rw [norm_smul, Complex.norm_exp, ContinuousLinearMap.norm_smulRight_apply]
    have hx' : ‖x - x₀‖ < r / 2 := by simpa [dist_eq_norm] using hx
    have w795422 : (ℓ i x).re ≤ (ℓ i x₀).re + r / 2 * ‖ℓ i‖ := by
      have h1 : (ℓ i x).re = (ℓ i x₀).re + (ℓ i (x - x₀)).re := by simp [map_sub]
      have h2 : (ℓ i (x - x₀)).re ≤ ‖ℓ i‖ * ‖x - x₀‖ := (re_le_norm _).trans ((ℓ i).le_opNorm _)
      have h3 : ‖ℓ i‖ * ‖x - x₀‖ ≤ ‖ℓ i‖ * (r / 2) := mul_le_mul_of_nonneg_left hx'.le (norm_nonneg _)
      linarith
    calc Real.exp (ℓ i x).re * (‖ℓ i‖ * ‖c i‖) ≤
          Real.exp ((ℓ i x₀).re + r / 2 * ‖ℓ i‖) * (‖ℓ i‖ * ‖c i‖) := by gcongr
      _ = _ := by ring
  · refine Summable.of_norm_bounded h fun i => ?_
    rw [norm_smul, Complex.norm_exp, mul_comm]
    gcongr
    exact le_add_of_nonneg_right (by positivity)

private theorem w079689 (ℓ : ι → E →L[ℂ] ℂ) {U : Set E} (hU : IsOpen U) (m : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (c : ι → F),
      (∀ x ∈ U, ∃ r > 0, Summable fun i => ‖c i‖ * Real.exp ((ℓ i x).re + r * ‖ℓ i‖)) →
      ∀ x ∈ U, ContDiffAt ℂ m (fun x => ∑' i, exp (ℓ i x) • c i) x := by
  induction m with
  | zero =>
    intro F _ _ _ c hc x hx
    refine contDiffAt_zero.2 ⟨U, hU.mem_nhds hx, fun y hy => ?_⟩
    obtain ⟨r, hr, h⟩ := hc y hy
    exact (w235843 ℓ c hr h).continuousAt.continuousWithinAt
  | succ m ih =>
    intro F _ _ _ c hc x hx
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => ∑' i, exp (ℓ i y) • (ℓ i).smulRight (c i), ⟨U, hU.mem_nhds hx, fun y hy => ?_⟩,
      ih (E →L[ℂ] F) (fun i => (ℓ i).smulRight (c i)) (fun y hy => ?_) x hx⟩
    · obtain ⟨r, hr, h⟩ := hc y hy
      exact w235843 ℓ c hr h
    · obtain ⟨r, hr, h⟩ := hc y hy
      refine ⟨r / 2, by positivity, (w673366 ℓ c y hr h).congr fun i => ?_⟩
      rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm ‖ℓ i‖]

end w763851

private def w833948 (u : Fin g → ℝ) : ((w574215 g → ℂ) × (Fin g → ℂ)) →L[ℂ] ℂ :=
  (∑ p : w574215 g, ((Real.pi : ℂ) * I * (2 * ((u p.1.1 : ℂ) * u p.1.2))) •
      (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℂ (w574215 g → ℂ) (Fin g → ℂ))) +
    ∑ j, (2 * Real.pi * I * u j) •
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ (w574215 g → ℂ) (Fin g → ℂ))

private theorem w918599 (u : Fin g → ℝ) (x : (w574215 g → ℂ) × (Fin g → ℂ)) :
    w833948 u x = ∑ p : w574215 g, (Real.pi : ℂ) * I * (2 * ((u p.1.1 : ℂ) * u p.1.2)) * x.1 p +
      ∑ j, 2 * Real.pi * I * u j * x.2 j := by
  simp [w833948]

private theorem w531973 (u : Fin g → ℝ) (x : (w574215 g → ℂ) × (Fin g → ℂ)) :
    w745677 (w708874 x.1) x.2 u = exp (w833948 u x) := by
  rw [w745677, w918599, w888679, dotProduct, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> refine Finset.sum_congr rfl fun _ _ => by ring

private theorem w087588 (u : Fin g → ℝ) :
    ‖w833948 u‖ ≤ 2 * Real.pi * Fintype.card (w574215 g) * ∑ j, u j ^ 2 + 2 * Real.pi * ∑ j, |u j| := by
  have hK : ∑ p : w574215 g, 2 * Real.pi * (|u p.1.1| * |u p.1.2|) + ∑ j, 2 * Real.pi * |u j| ≤
      2 * Real.pi * Fintype.card (w574215 g) * ∑ j, u j ^ 2 + 2 * Real.pi * ∑ j, |u j| := by
    have h1 : ∑ p : w574215 g, 2 * Real.pi * (|u p.1.1| * |u p.1.2|) ≤
        2 * Real.pi * Fintype.card (w574215 g) * ∑ j, u j ^ 2 :=
      calc ∑ p : w574215 g, 2 * Real.pi * (|u p.1.1| * |u p.1.2|) ≤
            ∑ _p : w574215 g, 2 * Real.pi * ∑ j, u j ^ 2 :=
            Finset.sum_le_sum fun p _ => by gcongr; exact w907570 u p.1.1 p.1.2
        _ = 2 * Real.pi * Fintype.card (w574215 g) * ∑ j, u j ^ 2 := by simp; ring
    have h2 : ∑ j, 2 * Real.pi * |u j| = 2 * Real.pi * ∑ j, |u j| := by rw [Finset.mul_sum]
    linarith
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_).trans hK
  rw [w918599, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  · have hc : ‖(Real.pi : ℂ) * I * (2 * ((u p.1.1 : ℂ) * u p.1.2))‖ = 2 * Real.pi * (|u p.1.1| * |u p.1.2|) := by
      simp [abs_of_pos Real.pi_pos]
      ring
    rw [norm_mul, hc]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm v.1 p).trans (norm_fst_le v)) (by positivity)
  · have hd : ‖2 * (Real.pi : ℂ) * I * u j‖ = 2 * Real.pi * |u j| := by
      simp [abs_of_pos Real.pi_pos]
    rw [norm_mul, hd]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm v.2 j).trans (norm_snd_le v)) (by positivity)

private theorem w572920 (s : Multiset (Fin g)) (a : Fin g → ℝ)
    {x : (w574215 g → ℂ) × (Fin g → ℂ)} (hx : w137641 (w708874 x.1)) :
    ∃ r > 0, Summable fun n : Fin g → ℤ => ‖w223043 s (fun j => (n j : ℝ) + a j)‖ *
      Real.exp ((w833948 (fun j => (n j : ℝ) + a j) x).re + r * ‖w833948 fun j => (n j : ℝ) + a j‖) := by
  obtain ⟨δ, hδ, hY⟩ := hx.w396860
  set N : ℝ := (Fintype.card (w574215 g) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set r := δ / (4 * (N + 1))
  have hr : 0 < r := by positivity
  have hrN : r * N ≤ δ / 4 := by
    simp only [r]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨r, hr, (w683668 s hδ hY a x.2 (2 * Real.pi * r)).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_⟩
  set u : Fin g → ℝ := fun j => (n j : ℝ) + a j
  have hL := w087588 u
  have hS : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have w795422 : Real.exp (w833948 u x).re = ‖w745677 (w708874 x.1) x.2 u‖ := by
    rw [w531973, Complex.norm_exp]
  have w354342 : r * ‖w833948 u‖ ≤ Real.pi * δ / 2 * ∑ j, u j ^ 2 + 2 * Real.pi * r * ∑ j, |u j| := by
    calc r * ‖w833948 u‖ ≤ r * (2 * Real.pi * N * ∑ j, u j ^ 2 + 2 * Real.pi * ∑ j, |u j|) :=
          mul_le_mul_of_nonneg_left hL hr.le
      _ = 2 * Real.pi * (r * N) * ∑ j, u j ^ 2 + 2 * Real.pi * r * ∑ j, |u j| := by ring
      _ ≤ 2 * Real.pi * (δ / 4) * ∑ j, u j ^ 2 + 2 * Real.pi * r * ∑ j, |u j| := by gcongr
      _ = _ := by ring
  rw [Real.exp_add, w795422, ← mul_assoc]
  gcongr

theorem w395468 (s : Multiset (Fin g)) (a : Fin g → ℝ) :
    ContDiffOn ℂ ∞ (fun x : (w574215 g → ℂ) × (Fin g → ℂ) => w909634 s (w708874 x.1) a x.2)
      {x | w137641 (w708874 x.1)} := by
  have hU : IsOpen {x : (w574215 g → ℂ) × (Fin g → ℂ) | w137641 (w708874 x.1)} :=
    w779041.preimage continuous_fst
  have hF : (fun x : (w574215 g → ℂ) × (Fin g → ℂ) => w909634 s (w708874 x.1) a x.2) =
      fun x => ∑' n : Fin g → ℤ, exp (w833948 (fun j => (n j : ℝ) + a j) x) •
        w223043 s (fun j => (n j : ℝ) + a j) := by
    funext x
    refine tsum_congr fun n => ?_
    rw [w531973, smul_eq_mul, mul_comm]
  rw [hF]
  exact contDiffOn_infty.2 fun m x hx => (w079689 _ hU m ℂ _
    (fun y hy => w572920 s a hy) x hx).contDiffWithinAt

end w439130.w611278
