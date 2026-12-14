import P.M61363
import P.M19857
import P.M65649

noncomputable section

open Polynomial

namespace w439130.w772194.w438592.w564264.w946877

open w439130.w772194 w439130.w772194.w438592.w564264.w626297
open w439130.w772194.w438592.w829726.w868063

variable {n : ℕ} (Z : v748001 n)

private theorem w993745 (ξ : v506607 n) (t : ℂ) :
    w021680 Z.eqn (ξ, t) = (Z.eqn.map (MvPolynomial.eval ξ)).eval t :=
  (eval_map _ _).symm

private theorem w096370 (ξ : v506607 n) : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _

private theorem w241608 (ξ : v506607 n) :
    (Z.eqn.map (MvPolynomial.eval ξ)).natDegree = Z.eqn.natDegree := Z.monic.natDegree_map _

private theorem v257379 (ξ : v506607 n) (t : ℂ) :
    t ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots ↔ w021680 Z.eqn (ξ, t) = 0 := by
  rw [mem_roots (w096370 Z ξ).ne_zero, IsRoot.def, w993745]

theorem w626765 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : v506607 n) (t : ℂ),
    w021680 Z.eqn (ξ, t) = 0 → ‖t‖ ≤ K * (1 + ‖ξ‖) ^ L := by
  choose c m hc hm using fun i => w648810 (Z.eqn.coeff i)
  have hc0 : 0 ≤ ∑ k ∈ Finset.range Z.eqn.natDegree, c k := Finset.sum_nonneg fun k _ => hc k
  refine ⟨1 + ∑ k ∈ Finset.range Z.eqn.natDegree, c k, ∑ k ∈ Finset.range Z.eqn.natDegree, m k,
    by linarith, fun ξ t ht => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := w606604 (w096370 Z ξ) ((v257379 Z ξ t).2 ht |> fun h =>
    (mem_roots (w096370 Z ξ).ne_zero).1 h)
  rw [w241608 Z ξ] at h1
  have w194551 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := one_le_pow₀ hX
  have hsum : ∑ k ∈ Finset.range Z.eqn.natDegree, ‖(Z.eqn.map (MvPolynomial.eval ξ)).coeff k‖ ≤
      (∑ k ∈ Finset.range Z.eqn.natDegree, c k) *
        (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [coeff_map]
    exact (hm k ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX
      (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hk)) (hc k))
  rw [add_mul, one_mul]
  linarith

theorem w194678 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : v506607 n) (t t' : ℂ),
    MvPolynomial.eval ξ Z.w739387 ≠ 0 → w021680 Z.eqn (ξ, t) = 0 → w021680 Z.eqn (ξ, t') = 0 → t ≠ t' →
      ‖MvPolynomial.eval ξ Z.w739387‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖ := by
  obtain ⟨w943703, Lr, hKr, w432456⟩ := w626765 Z
  obtain ⟨a, b, hab⟩ := Z.w096180
  obtain ⟨Cb, w091031, hb⟩ := w324537 b
  refine ⟨(|Cb| + 1) * (1 + w943703) ^ w091031 * (2 * w943703) ^ (Z.eqn.natDegree - 2),
    w091031 + Lr * w091031 + Lr * (Z.eqn.natDegree - 2), by positivity, fun ξ t t' _ ht ht' w713276 => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have w430777 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ w943703 * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => w432456 ξ u ((v257379 Z ξ u).1 hu)
  have w197245 := w373065 (w096370 Z ξ) hR ((v257379 Z ξ t).2 ht)
    ((v257379 Z ξ t').2 ht') w713276
  rw [w241608 Z ξ] at w197245
  have w358853 : (b.map (MvPolynomial.eval ξ)).eval t *
      (Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t = MvPolynomial.eval ξ Z.w739387 := by
    have h := congrArg (fun P => (P.map (MvPolynomial.eval ξ)).eval t) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, ← derivative_map] at h
    have hq : (Z.eqn.map (MvPolynomial.eval ξ)).eval t = 0 := by rw [← w993745]; exact ht
    rw [hq, mul_zero, zero_add] at h
    exact h
  have h1t : 1 + ‖t‖ ≤ (1 + w943703) * (1 + ‖ξ‖) ^ Lr := by
    have := w432456 ξ t ht
    rw [add_mul, one_mul]
    linarith
  have hbt : ‖(b.map (MvPolynomial.eval ξ)).eval t‖ ≤
      |Cb| * (1 + ‖ξ‖) ^ w091031 * ((1 + w943703) * (1 + ‖ξ‖) ^ Lr) ^ w091031 := by
    rw [eval_map]
    refine (hb ξ t).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (pow_le_pow_left₀ (by positivity) h1t w091031) (by positivity) (by positivity))
  calc ‖MvPolynomial.eval ξ Z.w739387‖
      = ‖(b.map (MvPolynomial.eval ξ)).eval t‖ *
          ‖(Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t‖ := by rw [← w358853, norm_mul]
    _ ≤ (|Cb| * (1 + ‖ξ‖) ^ w091031 * ((1 + w943703) * (1 + ‖ξ‖) ^ Lr) ^ w091031) *
          (‖t - t'‖ * (2 * (w943703 * (1 + ‖ξ‖) ^ Lr)) ^ (Z.eqn.natDegree - 2)) :=
        mul_le_mul hbt w197245 (norm_nonneg _) (by positivity)
    _ = |Cb| * (1 + w943703) ^ w091031 * (2 * w943703) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (w091031 + Lr * w091031 + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        simp only [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (|Cb| + 1) * (1 + w943703) ^ w091031 * (2 * w943703) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (w091031 + Lr * w091031 + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        gcongr
        linarith

theorem w552127 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : v506607 n) (t s : ℂ),
    w021680 Z.eqn (ξ, t) = 0 → ‖s - t‖ ≤ 1 → ‖w021680 Z.eqn (ξ, s)‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖s - t‖ := by
  obtain ⟨w943703, Lr, hKr, w432456⟩ := w626765 Z
  refine ⟨(2 * w943703 + 1) ^ (Z.eqn.natDegree - 1), Lr * (Z.eqn.natDegree - 1), by positivity,
    fun ξ t s ht hst => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have w430777 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ w943703 * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => w432456 ξ u ((v257379 Z ξ u).1 hu)
  have h := w820374 (w096370 Z ξ) hR ((v257379 Z ξ t).2 ht) s
  rw [w241608 Z ξ, ← w993745] at h
  have hs : ‖s‖ + w943703 * (1 + ‖ξ‖) ^ Lr ≤ (2 * w943703 + 1) * (1 + ‖ξ‖) ^ Lr := by
    have h1 := norm_sub_norm_le s t
    have h2 := w432456 ξ t ht
    nlinarith
  calc ‖w021680 Z.eqn (ξ, s)‖ ≤ ‖s - t‖ * (‖s‖ + w943703 * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := h
    _ ≤ ‖s - t‖ * ((2 * w943703 + 1) * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := by gcongr
    _ = (2 * w943703 + 1) ^ (Z.eqn.natDegree - 1) * (1 + ‖ξ‖) ^ (Lr * (Z.eqn.natDegree - 1)) *
          ‖s - t‖ := by
        simp only [mul_pow, ← pow_mul]; ring

theorem w437557 (ξ : v506607 n) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ‖w021680 Z.eqn (ξ, s)‖ < ρ ^ Z.eqn.natDegree) :
    ∃ t, w021680 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < ρ := by
  rw [w993745, ← w241608 Z ξ] at hs
  obtain ⟨t, ht, hst⟩ := w964652 (w096370 Z ξ) hρ hs
  exact ⟨t, (v257379 Z ξ t).1 ht, hst⟩

end w439130.w772194.w438592.w564264.w946877
