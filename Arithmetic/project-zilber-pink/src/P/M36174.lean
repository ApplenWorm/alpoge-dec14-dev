import Mathlib
import P.M52385
import P.M19542
import P.M99660

noncomputable section
namespace w810138.w751773
open Matrix Complex w810138.w881643
variable {g : ℕ}

theorem w091789 {σ : w300491 g} (hσ : σ.IsSymm) : (w073643 σ)ᵀ = -(w805591 σ * J (Fin g) ℂ) := by
  ext i j
  rcases j with j | j <;>
    simp [w073643, w805591, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem w403480 {σ : w300491 g} (hσ : σ.IsSymm) : (w805591 σ)ᵀ = -(J (Fin g) ℂ * w073643 σ) := by
  ext i j
  rcases i with i | i <;>
    simp [w073643, w805591, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem w663785 {σ t : w300491 g} (hσ : σ.IsSymm) (ht : t.IsSymm) :
    (w073643 σ * t * w805591 σ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * (w073643 σ * t * w805591 σ) = 0 := by
  rw [transpose_mul, transpose_mul, w091789 hσ, w403480 hσ, ht.eq]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J_squared, Matrix.mul_one]
  abel

theorem w785647 {m n : Type} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem w497974 {τ₀ : w300491 g} (h : τ₀ ∈ w499241 g) {s : w300491 g} (hs : s.IsSymm) : w238469 (w237774 τ₀ s) := by
  have hτ : τ₀.IsSymm := h.1
  have hb : (w199037 τ₀).IsSymm := hτ.map _
  have hs' : (s.map (starRingEnd ℂ)).IsSymm := hs.map _
  show (w237774 τ₀ s)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * w237774 τ₀ s = 0
  apply w490281
  have e1 := w663785 hb hs
  have e2 := w663785 hτ hs'
  rw [← w037308] at e2
  have hz : toC (0 : v460876 g ℝ) = 0 := by ext i j; simp [toC]
  rw [w081185, w128584, w128584, w761170, w162052, w482151, hz, transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  have w791086 : (w596062 τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * w596062 τ₀ s = 0 := e1
  calc _ = ((w596062 τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * w596062 τ₀ s) +
        (((w596062 τ₀ s).map (starRingEnd ℂ))ᵀ * J (Fin g) ℂ +
          J (Fin g) ℂ * (w596062 τ₀ s).map (starRingEnd ℂ)) := by abel
    _ = 0 := by rw [w791086, e2, add_zero]

theorem w124979 {τ₀ : w300491 g} (h : τ₀ ∈ w499241 g) (s : w300491 g) : w237774 τ₀ s ∈ v034485 τ₀ := by
  rw [v034485, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  apply w490281
  have hz : toC (0 : v460876 g ℝ) = 0 := by ext i j; simp [toC]
  have c1 := w854565 h s
  have c2 := w606587 h s
  have w915672 : toC (w040329 τ₀) * (w596062 τ₀ s).map (starRingEnd ℂ) = I • (w596062 τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c1
    simp only [Matrix.map_mul, w273380, w785647] at this
    simpa using this
  have w905775 : (w596062 τ₀ s).map (starRingEnd ℂ) * toC (w040329 τ₀) = (-I) • (w596062 τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c2
    simp only [Matrix.map_mul, w273380, w785647] at this
    simpa using this
  rw [w081185, w128584, w128584, w482151, hz, Matrix.mul_add, Matrix.add_mul, c1, c2, w915672, w905775]
  simp only [neg_smul]
  abel

theorem w246617 {τ₀ : w300491 g} (h : τ₀ ∈ w499241 g) {Y : v460876 g ℝ} (hY : Y ∈ v034485 τ₀) :
    w805591 (w199037 τ₀) * toC Y * w073643 τ₀ = 0 := by
  rw [v034485, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hY
  have hc : toC (w040329 τ₀) * toC Y = -(toC Y * toC (w040329 τ₀)) := by
    rw [← w128584, ← w128584, eq_neg_iff_add_eq_zero, ← w081185, hY]
    ext i j; simp [toC]
  have e1 : w805591 (w199037 τ₀) * (toC (w040329 τ₀) * toC Y) * w073643 τ₀ = I • (w805591 (w199037 τ₀) * toC Y * w073643 τ₀) := by
    rw [← Matrix.mul_assoc, w186695 h]
    simp only [Matrix.smul_mul]
  have e2 : w805591 (w199037 τ₀) * (toC (w040329 τ₀) * toC Y) * w073643 τ₀ =
      -(I • (w805591 (w199037 τ₀) * toC Y * w073643 τ₀)) := by
    rw [hc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, w450311 h]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have w694113 : (2 * I) • (w805591 (w199037 τ₀) * toC Y * w073643 τ₀) = 0 := by
    rw [two_mul, add_smul]
    rw [e1] at e2
    rw [eq_neg_iff_add_eq_zero] at e2
    exact e2
  exact (smul_eq_zero.mp w694113).resolve_left (by simp [Complex.I_ne_zero])

theorem w967566 {τ₀ : w300491 g} (h : τ₀ ∈ w499241 g) {Y : v460876 g ℝ} (hY : Y ∈ v034485 τ₀)
    (hS : w238469 Y) : ∃! s : w300491 g, s.IsSymm ∧ w237774 τ₀ s = Y := by
  have hτ : τ₀.IsSymm := h.1
  set y : Matrix (Fin g) (Fin g) ℝ := τ₀.map im with hy
  have w557112 : IsUnit y.det := (h.2.det_pos).ne'.isUnit
  have w430652 : y.IsSymm := hτ.map _
  set y' : w300491 g := y.map ofReal with hy'
  set W : w300491 g := (y⁻¹).map ofReal with hW
  have key : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have w395006 : W * y' = 1 := by
    rw [hW, hy', ← key, Matrix.nonsing_inv_mul _ w557112, Matrix.map_one _ ofReal_zero ofReal_one]
  have w072924 : y' * W = 1 := by
    rw [hW, hy', ← key, Matrix.mul_nonsing_inv _ w557112, Matrix.map_one _ ofReal_zero ofReal_one]
  have hsplit : w073643 τ₀ * W * w805591 (w199037 τ₀) - w073643 (w199037 τ₀) * W * w805591 τ₀ = (2 * I) • 1 := split h
  have w333658 : w805591 (w199037 τ₀) * (toC Y * w073643 τ₀) = 0 := by
    rw [← Matrix.mul_assoc]; exact w246617 h hY
  have w297935 : w073643 (w199037 τ₀) * (W * (w805591 τ₀ * (toC Y * w073643 τ₀))) = -((2 * I) • (toC Y * w073643 τ₀)) := by
    have := congrArg (· * (toC Y * w073643 τ₀)) hsplit
    simp only [Matrix.sub_mul, Matrix.mul_assoc, w333658, Matrix.mul_zero, zero_sub, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [← this, neg_neg]
  have w492727 : (toC Y)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * toC Y) := by
    have := congrArg toC hS
    rw [w081185, w128584, w128584, w761170, w162052] at this
    rw [eq_neg_iff_add_eq_zero, this]
    ext i j; simp [toC]
  have w970608 : Wᵀ = W := by
    rw [hW, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv, w430652.eq]
  have w463283 : (w805591 τ₀ * toC Y * w073643 τ₀)ᵀ = w805591 τ₀ * toC Y * w073643 τ₀ := by
    rw [transpose_mul, transpose_mul, w091789 hτ, w403480 hτ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have w303204 : ∀ X : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ, J (Fin g) ℂ * (J (Fin g) ℂ * X) = -X := by
      intro X; rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (toC Y)ᵀ, w492727, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (J (Fin g) ℂ) (toC Y), w303204, neg_neg]
  refine ⟨(1 / 4 : ℂ) • (W * (w805591 τ₀ * toC Y * w073643 τ₀) * W), ⟨?_, ?_⟩, ?_⟩
  · show (_)ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, w970608, w463283]
    simp only [Matrix.mul_assoc]
  · apply w398535 h
    rw [w482151, w037308, Matrix.add_mul]
    simp only [w596062, Matrix.mul_assoc, w399365, Matrix.mul_zero, add_zero]
    have w646408 : w805591 (w199037 τ₀) * w073643 τ₀ = (2 * I) • y' := w389883 τ₀
    rw [w646408]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, w395006, Matrix.mul_one, w297935,
      smul_neg]
    rw [← neg_smul]
    have hc : -(2 * I * (1 / 4) * (2 * I)) = 1 := by
      ring_nf; rw [I_sq]; norm_num
    rw [hc, one_smul]
  · rintro s' ⟨-, hs'⟩
    have w221939 : w805591 τ₀ * toC (w237774 τ₀ s') * w073643 τ₀ = (4 : ℂ) • (y' * s' * y') := w599500 τ₀ s'
    rw [hs'] at w221939
    rw [w221939, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show W * (y' * s' * y') * W = W * y' * s' * (y' * W) by simp only [Matrix.mul_assoc], w395006, w072924,
      Matrix.one_mul, Matrix.mul_one]
    norm_num

end w810138.w751773
