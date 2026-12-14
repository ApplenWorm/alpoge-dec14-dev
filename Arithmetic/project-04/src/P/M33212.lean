import P.M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace w439130.w705092.Core
open w772194 (v506607 w142498)

private lemma w584610 {n : ℕ} (ξ : v506607 n) : 0 ≤ w142498 ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma w156146 {n : ℕ} (ξ z : v506607 n) (h : ‖z - ξ‖ ≤ 1) :
    1 + w142498 z ≤ (2 * n + 2) * (1 + w142498 ξ) := by
  have hi : ∀ i, ‖z i‖ ^ 2 ≤ 2 * ‖ξ i‖ ^ 2 + 2 := by
    intro i
    have h1 : ‖z i - ξ i‖ ≤ 1 := by simpa using (norm_le_pi_norm (z - ξ) i).trans h
    have h2 : ‖z i‖ ≤ ‖ξ i‖ + 1 := by
      calc ‖z i‖ = ‖(z i - ξ i) + ξ i‖ := by rw [sub_add_cancel]
        _ ≤ ‖z i - ξ i‖ + ‖ξ i‖ := norm_add_le _ _
        _ ≤ ‖ξ i‖ + 1 := by linarith
    have h0 : 0 ≤ ‖z i‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖ξ i‖ - 1), mul_le_mul h2 h2 h0 (by positivity)]
  have hs : w142498 z ≤ 2 * w142498 ξ + 2 * n := by
    unfold w142498
    calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, (2 * ‖ξ i‖ ^ 2 + 2) := Finset.sum_le_sum fun i _ => hi i
      _ = 2 * ∑ i, ‖ξ i‖ ^ 2 + 2 * n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        ring
  have h0 := w584610 ξ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma w471186 {n : ℕ} (ξ : v506607 n) {r : ℝ} (hr : 0 < r) :
    volume (ball ξ r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n) := by
  rw [volume_pi_ball ξ hr]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm]
  congr 2
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

private lemma w802764 (l : v602443) {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n)
    (hU : U.w169128) (F : X → ℂ) (hF : U.w750543 F) {x : X} (hx : x ∈ U.Ω) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hΔ : ∀ ζ ∈ ball (U.p x) r, MvPolynomial.eval ζ U.Δ ≠ 0) :
    ENNReal.ofReal (‖F x‖ ^ 2 * (Real.pi * r ^ 2) ^ n) ≤
      ENNReal.ofReal (((2 * n + 2) * (1 + w142498 (U.p x))) ^ (n + 1)) *
        U.v296260 fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + w142498 (U.p z)) ^ (n + 1))⁻¹ := by
  obtain ⟨-, -, w291618, -, -, -, -, -⟩ := l.w793227 n X U hU
  obtain ⟨σ, hσ, hbij⟩ := w291618 (ball (U.p x) r) isOpen_ball (convex_ball (U.p x) r) hΔ
  have hxf : x ∈ U.v288850 (U.p x) := ⟨hx, rfl⟩
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (mem_ball_self hr)).surjOn hxf
  have hi' : σ i (U.p x) = x := hi
  have hd : DifferentiableOn ℂ (F ∘ σ i) (ball (U.p x) r) := hF _ _ (hσ i)
  have w495259 := ((l.w519636.w357069 n (ball (U.p x) r) isOpen_ball).1 (F ∘ σ i) hd).2 (U.p x) r hr subset_rfl
  simp only [Function.comp_apply, hi'] at w495259
  rw [w471186 (U.p x) hr, ← ENNReal.ofReal_mul (sq_nonneg _)] at w495259
  refine w495259.trans ?_
  calc ∫⁻ z in ball (U.p x) r, ENNReal.ofReal (‖F (σ i z)‖ ^ 2)
      ≤ ∫⁻ z in ball (U.p x) r, ENNReal.ofReal (((2 * n + 2) * (1 + w142498 (U.p x))) ^ (n + 1)) *
          ∑' y : U.v288850 z, ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + w142498 (U.p y)) ^ (n + 1))⁻¹ := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        have hz' := (hσ i).2.2 z hz
        have hle : (1 + w142498 z) ^ (n + 1) ≤ ((2 * n + 2) * (1 + w142498 (U.p x))) ^ (n + 1) := by
          refine pow_le_pow_left₀ (by linarith [w584610 z]) (w156146 _ _ ?_) _
          rw [← dist_eq_norm]
          exact (mem_ball.1 hz).le.trans hr1
        have hpos : 0 < (1 + w142498 z) ^ (n + 1) := by have := w584610 z; positivity
        calc ENNReal.ofReal (‖F (σ i z)‖ ^ 2)
            = ENNReal.ofReal ((1 + w142498 z) ^ (n + 1) * (‖F (σ i z)‖ ^ 2 * ((1 + w142498 z) ^ (n + 1))⁻¹)) := by
              congr 1
              field_simp
          _ ≤ ENNReal.ofReal (((2 * n + 2) * (1 + w142498 (U.p x))) ^ (n + 1) *
                (‖F (σ i z)‖ ^ 2 * ((1 + w142498 z) ^ (n + 1))⁻¹)) := by
              gcongr
          _ = ENNReal.ofReal (((2 * n + 2) * (1 + w142498 (U.p x))) ^ (n + 1)) *
                (‖F (σ i z)‖ₑ ^ 2 * ENNReal.ofReal ((1 + w142498 (U.p (σ i z))) ^ (n + 1))⁻¹) := by
              rw [hz'.2, ENNReal.ofReal_mul (by have := w584610 (U.p x); positivity),
                ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          _ ≤ _ := by
              gcongr
              exact ENNReal.le_tsum (f := fun y : U.v288850 z =>
                ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + w142498 (U.p y)) ^ (n + 1))⁻¹) ⟨σ i z, hz'.1, hz'.2⟩
    _ = ENNReal.ofReal (((2 * n + 2) * (1 + w142498 (U.p x))) ^ (n + 1)) *
          ∫⁻ z in ball (U.p x) r, ∑' y : U.v288850 z, ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + w142498 (U.p y)) ^ (n + 1))⁻¹ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact setLIntegral_le_lintegral _ _

theorem w205110 : w279989 := by
  intro l e w647901 n Δ
  obtain ⟨C, hC⟩ := w647901 n
  obtain ⟨cg, hcg, w328243⟩ := e.w938749 n Δ
  refine ⟨n + 1 + 2 * Δ.totalDegree * n, fun X _ U hU w358724 x₀ hx₀ => ?_⟩
  subst w358724
  set D := U.Δ.totalDegree
  have w647932 : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  obtain ⟨F, ⟨w134715, w727759, w857705⟩, w203289, hF0, -⟩ := hC X U (Fin 1) (fun _ _ => (1 : ℂ)) 0 hU
    (fun _ _ _ _ => differentiableOn_const 1) le_rfl x₀ hx₀ (by simp [v728589, w142498])
  have w912463 : ∀ z, U.v434556 (fun (_ : Fin 1) (_ : X) => (1 : ℂ)) 0 (n + 1) z =
      ENNReal.ofReal ((1 + w142498 (U.p z)) ^ (n + 1))⁻¹ := by
    intro z
    simp only [w166840.v434556, neg_zero, ENNReal.rpow_zero, one_mul]
  simp only [w912463] at w857705
  set M := (U.v296260 fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + w142498 (U.p z)) ^ (n + 1))⁻¹).toReal
  have w775561 : (U.v296260 fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + w142498 (U.p z)) ^ (n + 1))⁻¹) = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal w857705.ne).symm
  set a : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ n)⁻¹ with ha
  have hP : U.w750543 fun x => MvPolynomial.eval (U.p x) U.Δ := ((l.w998366 n X U hU).1 U.Δ).1
  have w684597 : 0 < (Real.pi * cg ^ 2) ^ n := by have := Real.pi_pos; positivity
  refine ⟨fun x => a * MvPolynomial.eval (U.p x) U.Δ ^ n * F x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro O σ hσ
    exact (((hP O σ hσ).pow n).const_mul a).mul (w134715 O σ hσ)
  · intro x hx
    simp [w727759 x hx]
  · refine ⟨‖a‖ ^ 2 * (2 * n + 2) ^ (n + 1) * M / (Real.pi * cg ^ 2) ^ n, fun x hx => ?_⟩
    set A := ‖MvPolynomial.eval (U.p x) U.Δ‖ with hA
    set Y := 1 + w142498 (U.p x) with hY
    have w671926 : 0 < A := norm_pos_iff.2 (w647932 x hx)
    have w722820 : 1 ≤ Y := by linarith [w584610 (U.p x)]
    have w227441 : 0 < Y ^ D := by positivity
    obtain ⟨w188582, w150038⟩ := w328243 (U.p x)
    set r := cg * A / Y ^ D
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := (div_le_one w227441).2 w188582
    have hball : ∀ ζ ∈ ball (U.p x) r, MvPolynomial.eval ζ U.Δ ≠ 0 := by
      intro ζ hζ h0
      have := w150038 ζ (ball_subset_closedBall hζ)
      rw [h0, zero_sub, norm_neg] at this
      linarith
    have w850081 := w802764 l U hU F w134715 hx hr0 hr1 hball
    rw [w775561, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at w850081
    have w488809 : r * Y ^ D = cg * A := div_mul_cancel₀ _ w227441.ne'
    have w036682 : A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n = (Real.pi * r ^ 2) ^ n * Y ^ (2 * D * n) := by
      calc A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n = (Real.pi * (cg * A) ^ 2) ^ n := by ring
        _ = (Real.pi * (r * Y ^ D) ^ 2) ^ n := by rw [w488809]
        _ = _ := by ring
    have w354342 : Real.exp ((((n + 1 + 2 * D * n : ℕ) : ℝ) • U.α) x) = Y ^ (n + 1 + 2 * D * n) := by
      rw [Pi.smul_apply, smul_eq_mul, w166840.α, mul_comm, ← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast]
    rw [← hY] at w850081
    beta_reduce
    rw [w354342, div_mul_eq_mul_div, le_div_iff₀ w684597]
    have hnorm : ‖a * MvPolynomial.eval (U.p x) U.Δ ^ n * F x‖ ^ 2 = ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, ← hA]
      ring
    rw [hnorm]
    calc ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 * (Real.pi * cg ^ 2) ^ n
        = ‖a‖ ^ 2 * Y ^ (2 * D * n) * (‖F x‖ ^ 2 * (Real.pi * r ^ 2) ^ n) := by
          rw [show ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 * (Real.pi * cg ^ 2) ^ n =
            ‖a‖ ^ 2 * ‖F x‖ ^ 2 * (A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n) by ring, w036682]
          ring
      _ ≤ ‖a‖ ^ 2 * Y ^ (2 * D * n) * (((2 * n + 2) * Y) ^ (n + 1) * M) := by gcongr
      _ = _ := by
          rw [mul_pow, pow_add Y (n + 1) (2 * D * n)]
          ring
  · have h := w647932 x₀ hx₀
    simp only [ha]
    rw [w203289, mul_one, inv_mul_cancel₀ (pow_ne_zero _ h)]
  · intro x hx w713276
    simp [hF0 x hx w713276]

end w439130.w705092.Core
