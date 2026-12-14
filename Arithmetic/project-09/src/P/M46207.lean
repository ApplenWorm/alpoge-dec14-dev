import Mathlib
import P.M13091
import P.M20048

open MeasureTheory Metric Set MvPolynomial
open scoped ContDiff

namespace w439130.w772194.w187975.w316125

variable {d : ℕ}

open w439130.w772194.w187975.w907629 w439130.w772194.w187975.w051002

private lemma w585398 (p : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  by_cases hsi : s i = 0
  · simp [hsi]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ s := by
      intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have hsum : (s - Finsupp.single i 1).sum (fun _ => id) + 1 = s.sum (fun _ e => e) := by
      conv_rhs => rw [← tsub_add_cancel_of_le hle]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      rfl
    have := le_totalDegree hs
    omega

private lemma w116640 (p : MvPolynomial (Fin d) ℝ) :
    (∑ j, pderiv j (pderiv j p)).totalDegree ≤ p.totalDegree - 2 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  have h1 := w585398 (pderiv j p) j
  have h2 := w585398 p j
  omega

private noncomputable def w909072 (r : ℝ) : MvPolynomial (Fin d) ℝ := C (r ^ 2) - ∑ i, X i ^ 2

private lemma w467585 (r : ℝ) : (w909072 (d := d) r).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  simp

private lemma w558431 (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    eval (fun i => y i) (w909072 r) = r ^ 2 - ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [w909072]

private lemma w943563 {r : ℝ} (hr : 0 < r) (Q : MvPolynomial (Fin d) ℝ)
    (hQ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, eval (fun i => y i) Q = 0) : Q = 0 := by
  set N := Q.totalDegree
  have hpos : (0 : ℝ) < (N + 1) * (d + 1) := by positivity
  set ε := r / ((N + 1) * (d + 1)) with hε
  have hε0 : 0 < ε := div_pos hr hpos
  refine eq_zero_of_eval_zero_at_prod_finset Q
    (fun _ => (Finset.range (N + 1)).image (fun k : ℕ => (k : ℝ) * ε)) (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ (fun a b h => by simpa [hε0.ne'] using h), Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree Q i)
  · have hxi : ∀ i, 0 ≤ x i ∧ x i ≤ r / (d + 1) := by
      intro i
      obtain ⟨k, hk, hki⟩ := Finset.mem_image.1 (hx i)
      rw [← hki]
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine ⟨by positivity, ?_⟩
      calc (k : ℝ) * ε ≤ (N + 1) * ε := by gcongr; linarith
        _ = r / (d + 1) := by rw [hε]; field_simp
    have hy : WithLp.toLp 2 x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' hr]
      calc ∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) i‖ ^ 2 ≤ ∑ _i : Fin d, (r / (d + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [Real.norm_eq_abs, sq_abs]
            exact pow_le_pow_left₀ (hxi i).1 (hxi i).2 2
        _ = d * (r / (d + 1)) ^ 2 := by simp
        _ < r ^ 2 := by
            rw [div_pow, mul_div_assoc']
            rw [div_lt_iff₀ (by positivity)]
            have : (d : ℝ) < (d + 1) ^ 2 := by nlinarith
            nlinarith [sq_pos_of_pos hr]
    simpa using hQ _ hy

private noncomputable def w124078 (r : ℝ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ where
  toFun Q := ∑ j, pderiv j (pderiv j (w909072 r * Q))
  map_add' Q R := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Q := by simp [Finset.smul_sum]

private lemma w239698 {r : ℝ} {m : ℕ} (Q : MvPolynomial (Fin d) ℝ)
    (hQ : Q ∈ restrictTotalDegree (Fin d) ℝ m) : w124078 r Q ∈ restrictTotalDegree (Fin d) ℝ m := by
  rw [mem_restrictTotalDegree] at hQ ⊢
  have h1 := w116640 (w909072 r * Q)
  have h2 := (totalDegree_mul (w909072 r) Q).trans (add_le_add (w467585 r) hQ)
  exact h1.trans (by omega)

private lemma w962459 (hd : 0 < d) {r : ℝ} (hr : 0 < r) (Q : MvPolynomial (Fin d) ℝ)
    (hQ : w124078 r Q = 0) : Q = 0 := by
  have hF := w091199 hd (fun x : EuclideanSpace ℝ (Fin d) =>
    eval (fun i => x i) (w909072 r * Q)) hr (w612280 _)
    (fun y => by rw [w389972]; exact (congrArg (eval _) hQ).trans (map_zero _))
    (fun y hy => by rw [eval_mul, w558431, mem_sphere_zero_iff_norm.1 hy]; ring)
  refine w943563 hr Q fun y hy => ?_
  have h := hF y (ball_subset_closedBall hy)
  rw [eval_mul, w558431] at h
  have w713276 : r ^ 2 - ‖y‖ ^ 2 ≠ 0 := by
    have : ‖y‖ < r := mem_ball_zero_iff.1 hy
    have : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith
  exact (mul_eq_zero.1 h).resolve_left w713276

theorem w947953 (hd : 0 < d) (P : MvPolynomial (Fin d) ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ h : MvPolynomial (Fin d) ℝ, ∑ j, pderiv j (pderiv j h) = 0 ∧
      ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) r, eval (fun i => y i) h = eval (fun i => y i) P := by
  set V := restrictTotalDegree (Fin d) ℝ P.totalDegree
  let T : V →ₗ[ℝ] V := (w124078 r).restrict fun Q hQ => w239698 Q hQ
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun Q hQ => Subtype.ext ?_
    exact w962459 hd hr Q.1 (congrArg Subtype.val hQ)
  have hmem : ∑ j, pderiv j (pderiv j P) ∈ V := by
    rw [mem_restrictTotalDegree]
    exact (w116640 P).trans (Nat.sub_le _ _)
  obtain ⟨Q, hQ⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨_, hmem⟩
  have hQ' : w124078 r Q.1 = ∑ j, pderiv j (pderiv j P) := congrArg Subtype.val hQ
  refine ⟨P - w909072 r * Q.1, ?_, fun y hy => ?_⟩
  · simp only [map_sub, Finset.sum_sub_distrib]
    rw [← hQ']
    exact sub_eq_zero.2 rfl
  · rw [map_sub, eval_mul, w558431, mem_sphere_zero_iff_norm.1 hy]
    ring

end w439130.w772194.w187975.w316125
