module

public import P.M04716
public import P.M41277

@[expose] public section

namespace w920300.w983485

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def w365541 (θ φ : G → ℂ) : ℂ :=
  ∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)

theorem w398745 (θ φ : G → ℂ) (c : ℝ) :
    w365541 θ (fun τ => (c : ℂ) * φ τ) = ((c ^ 2 : ℝ) : ℂ) * w365541 θ φ := by
  simp only [w365541, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  push_cast
  ring

theorem w599693 (θ φ : G → ℂ) :
    w365541 (fun σ => starRingEnd ℂ (θ σ)) (fun τ => starRingEnd ℂ (φ τ)) =
      starRingEnd ℂ (w365541 θ φ) := by
  simp only [w365541, map_sum, map_mul, Complex.conj_conj]

theorem w924114 (θ e : G → ℂ) (h0 : ∑ σ : G, θ σ = 0) (B : ℂ) :
    w365541 θ (fun τ => B + e τ) = w365541 θ e := by
  have key : ∀ σ : G, ∑ τ : G, (B + e (σ * τ)) * starRingEnd ℂ (B + e τ) =
      (∑ τ : G, (B * starRingEnd ℂ B + B * starRingEnd ℂ (e τ) + e τ * starRingEnd ℂ B)) +
        ∑ τ : G, e (σ * τ) * starRingEnd ℂ (e τ) := by
    intro σ
    have hs : ∑ τ : G, e (σ * τ) * starRingEnd ℂ B = ∑ τ : G, e τ * starRingEnd ℂ B :=
      Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
    simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, hs]
    ring
  unfold w365541
  simp_rw [key, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, zero_add]

theorem w247923 (θ φ e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖φ τ‖ ≤ a)
    (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖w365541 θ (fun τ => φ τ + e τ) - w365541 θ φ‖ ≤
      (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  unfold w365541
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hτ : ∀ τ : G, ‖(φ (σ * τ) + e (σ * τ)) * starRingEnd ℂ (φ τ + e τ) -
      φ (σ * τ) * starRingEnd ℂ (φ τ)‖ ≤ 2 * a * b + b ^ 2 := by
    intro τ
    have e1 : (φ (σ * τ) + e (σ * τ)) * starRingEnd ℂ (φ τ + e τ) -
        φ (σ * τ) * starRingEnd ℂ (φ τ) = φ (σ * τ) * starRingEnd ℂ (e τ) +
          e (σ * τ) * starRingEnd ℂ (φ τ) + e (σ * τ) * starRingEnd ℂ (e τ) := by
      rw [map_add]
      ring
    rw [e1]
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    have w455118 : 0 ≤ a := (norm_nonneg _).trans (ha τ)
    have w035723 : 0 ≤ b := (norm_nonneg _).trans (hb τ)
    have m1 := mul_le_mul (ha (σ * τ)) (hb τ) (norm_nonneg _) w455118
    have w066881 := mul_le_mul (hb (σ * τ)) (ha τ) (norm_nonneg _) w035723
    have w894543 := mul_le_mul (hb (σ * τ)) (hb τ) (norm_nonneg _) w035723
    nlinarith
  calc _ ≤ ∑ τ : G, (2 * a * b + b ^ 2) := Finset.sum_le_sum fun τ _ => hτ τ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w579487 {θ : G → ℂ} (h : ¬ w959766 θ) :
    ∃ φ : G → ℂ, (∀ τ, ‖φ τ‖ ≤ 1) ∧ (w365541 θ φ).re < 0 := by
  simp only [w959766, not_forall, not_le] at h
  obtain ⟨φ, hφ⟩ := h
  set c : ℝ := 1 + ∑ τ : G, ‖φ τ‖ with w215133
  have hc : 0 < c := by positivity
  refine ⟨fun τ => ((c⁻¹ : ℝ) : ℂ) * φ τ, fun τ => ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc),
      inv_mul_le_iff₀ hc]
    have : ‖φ τ‖ ≤ ∑ τ : G, ‖φ τ‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (φ i)) (Finset.mem_univ τ)
    linarith
  · rw [w398745, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hφ

theorem w700780 {θ : G → ℂ} (hθ : ∀ σ, starRingEnd ℂ (θ σ) = θ σ) (φ : G → ℂ) :
    (w365541 θ φ).re = (w365541 θ (fun τ => ((φ τ).re : ℂ))).re +
      (w365541 θ (fun τ => ((φ τ).im : ℂ))).re := by
  have w588651 : ∀ σ, (θ σ).im = 0 := fun σ => by
    have := congrArg Complex.im (hθ σ)
    simp only [Complex.conj_im] at this
    linarith
  simp only [w365541, Complex.re_sum, Complex.mul_re, Complex.im_sum, w588651, zero_mul, sub_zero,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← Finset.sum_add_distrib,
    ← mul_add]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

theorem w649883 {θ : G → ℂ} (hθ : ∀ σ, starRingEnd ℂ (θ σ) = θ σ)
    (h : ¬ w959766 θ) :
    ∃ x : G → ℝ, (∀ τ, |x τ| ≤ 1) ∧ (w365541 θ (fun τ => (x τ : ℂ))).re < 0 := by
  obtain ⟨φ, hφ1, hφ⟩ := w579487 h
  rw [w700780 hθ] at hφ
  by_cases hx : (w365541 θ (fun τ => ((φ τ).re : ℂ))).re < 0
  · exact ⟨fun τ => (φ τ).re, fun τ => (Complex.abs_re_le_norm _).trans (hφ1 τ), hx⟩
  · refine ⟨fun τ => (φ τ).im, fun τ => (Complex.abs_im_le_norm _).trans (hφ1 τ), ?_⟩
    linarith

theorem w406503 (D : v478720 sh) (T t : ℝ) (F : G → ℝ → ℝ) :
    ∑ k, (analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) * (D.v137121 T k F F t).re =
      (w365541 (D.v384309 t) (fun τ => w857576 T (F τ) t)).re := by
  have h1 : ∀ k, (analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) * (D.v137121 T k F F t).re =
      (((analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) : ℂ) * D.v137121 T k F F t).re :=
    fun k => (Complex.re_ofReal_mul _ _).symm
  simp_rw [h1, ← Complex.re_sum]
  congr 1
  simp only [v478720.v137121, w365541, v478720.v384309, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

end w920300.w983485
