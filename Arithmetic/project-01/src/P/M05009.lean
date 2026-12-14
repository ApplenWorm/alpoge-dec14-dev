import Mathlib
import P.M70019
import P.M19245

set_option autoImplicit false
namespace w810138

open Matrix

section

variable {κ : Type} [Fintype κ]

private lemma w488213 {Q : Matrix κ κ ℝ} (hs : Q.IsSymm)
    (hp : ∀ m : κ → ℝ, 0 ≤ m ⬝ᵥ Q *ᵥ m) (u v : κ → ℝ) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have hvu : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hs.eq]
  have h : ∀ t : ℝ,
      0 ≤ (v ⬝ᵥ Q *ᵥ v) * (t * t) + 2 * (u ⬝ᵥ Q *ᵥ v) * t + u ⬝ᵥ Q *ᵥ u := by
    intro t
    have := hp (u + t • v)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvu] at this
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

private lemma w751128 [DecidableEq κ] {c : ℝ} (hc : 0 ≤ c) {Q : Matrix κ κ ℝ} {χ : κ → ℝ}
    (hs : Q.IsSymm) (hχ : ∀ i, 0 < χ i)
    (hq : ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m) :
    c ^ Fintype.card κ * ∏ i, χ i ≤ Q.det := by
  set s : κ → ℝ := fun i => (Real.sqrt (χ i))⁻¹
  have w583293 : ∀ i, χ i * s i ^ 2 = 1 := by
    intro i
    simp only [s, inv_pow, Real.sq_sqrt (hχ i).le]
    exact mul_inv_cancel₀ (hχ i).ne'
  have w261472 : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hs
  have hM := isHermitian_conjTranspose_mul_mul (diagonal s) w261472
  have w365541 : ∀ w : κ → ℝ, w ⬝ᵥ ((diagonal s)ᴴ * Q * diagonal s) *ᵥ w =
      (diagonal s *ᵥ w) ⬝ᵥ Q *ᵥ (diagonal s *ᵥ w) := by
    intro w
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial,
      vecMul_transpose]
  have w022294 : ∀ i, c ≤ hM.eigenvalues i := by
    intro i
    have w573381 : ∑ k, (hM.eigenvectorBasis i) k ^ 2 = 1 := by
      have h1 := hM.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [hM.eigenvalues_eq i, RCLike.re_to_real, star_trivial, w365541]
    refine le_trans (le_of_eq ?_) (hq _)
    have hsum : ∑ k, χ k * (diagonal s *ᵥ ⇑(hM.eigenvectorBasis i)) k ^ 2 = 1 := by
      rw [← w573381]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mulVec_diagonal, mul_pow, ← mul_assoc, w583293, one_mul]
    rw [hsum, mul_one]
  have w584815 : ((diagonal s)ᴴ * Q * diagonal s).det * ∏ i, χ i = Q.det := by
    rw [det_mul, det_mul, det_conjTranspose, star_trivial, det_diagonal]
    have : (∏ i, s i) * (∏ i, s i) * ∏ i, χ i = 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by rw [← w583293 i]; ring
    linear_combination Q.det * this
  rw [← w584815, hM.det_eq_prod_eigenvalues]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (hχ i).le)
  calc c ^ Fintype.card κ = ∏ _i : κ, c := by simp
    _ ≤ ∏ i, hM.eigenvalues i := Finset.prod_le_prod₀ (fun _ _ => hc) fun i _ => w022294 i
    _ = ∏ i, ((hM.eigenvalues i : ℝ) : ℝ) := rfl

end

theorem w389975 : w131997 := by
  intro κ _ _ c hc R₀ hR hκ hcR
  set n := Fintype.card κ with hn
  set K : ℝ := (n.factorial : ℝ) * (c⁻¹ + 1) ^ n / c ^ n with hK
  have hK0 : 0 ≤ K := by positivity
  have w143865 : 0 ≤ (n : ℝ) / c := by positivity
  have hL : 0 < K + n / c + 1 := by positivity
  refine ⟨(K + n / c + 1)⁻¹, w299695.w813788 hR (by rw [inv_inv, hK]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), inv_pos.mpr hL, ?_⟩
  clear hcR hκ hR
  rintro Q χ ⟨hs, hχ, w023342, hq⟩
  have w728137 : 0 < ∏ i, χ i := Finset.prod_pos fun i _ => hχ i
  have w557112 := w751128 hc.le hs hχ hq
  have w647476 : 0 < Q.det := lt_of_lt_of_le (mul_pos (pow_pos hc n) w728137) w557112
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr w647476.ne'
  have w790116 : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v =>
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => mul_nonneg (hχ i).le (sq_nonneg _)))
      (hq v)
  have hpos : Q.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hs, fun x hx => ?_⟩
    rw [star_trivial]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra h
      exact hx (funext fun k => not_not.mp fun hk => h ⟨k, hk⟩)
    refine lt_of_lt_of_le (mul_pos hc ?_) (hq x)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hχ i).le (sq_nonneg _))
      ⟨k, Finset.mem_univ _, mul_pos (hχ k) (by positivity)⟩
  set B : Matrix κ κ ℝ := diagonal (fun i => (χ i)⁻¹) * Q with hB
  have w907695 : c ^ n ≤ B.det := by
    rw [hB, det_mul, det_diagonal, Finset.prod_inv_distrib, le_inv_mul_iff₀ w728137]
    linarith [w557112, mul_comm (∏ i, χ i) (c ^ n)]
  have w633376 : 0 < B.det := lt_of_lt_of_le (pow_pos hc n) w907695
  have w313712 : diagonal χ * diagonal (fun i => (χ i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hχ i).ne')
  have hinv : Q⁻¹ = B⁻¹ * diagonal (fun i => (χ i)⁻¹) := by
    apply inv_eq_right_inv
    have w290141 : Q = diagonal χ * B := by rw [hB, ← Matrix.mul_assoc, w313712, Matrix.one_mul]
    rw [w290141, Matrix.mul_assoc, ← Matrix.mul_assoc B, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr
      w633376.ne'), Matrix.one_mul, w313712]
  have hadj : ∀ i j, |B.adjugate i j| ≤ (n.factorial : ℝ) * (c⁻¹ + 1) ^ n := by
    intro i j
    rw [adjugate_apply]
    have h := det_le (abv := AbsoluteValue.abs) (A := B.updateRow j (Pi.single i 1))
      (x := c⁻¹ + 1) ?_
    · simpa [nsmul_eq_mul] using h
    intro k l
    have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    simp only [AbsoluteValue.abs_apply, updateRow_apply]
    split_ifs
    · have h1 : |(Pi.single i (1 : ℝ) : κ → ℝ) l| ≤ 1 := by
        by_cases h : l = i
        · subst h; simp
        · simp [h]
      linarith
    · have h1 : |B k l| ≤ c⁻¹ := by
        rw [hB, diagonal_mul, abs_mul, abs_of_pos (inv_pos.mpr (hχ k)), inv_mul_le_iff₀ (hχ k),
          le_mul_inv_iff₀ hc]
        nlinarith [w023342 k l]
      linarith
  have w037827 : ∀ i j, |B⁻¹ i j| ≤ K := by
    intro i j
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos w633376, hK, div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (pow_pos hc n) w907695) (hadj i j) (abs_nonneg _)
      (inv_nonneg.mpr (pow_pos hc n).le)
  have w982931 : (K + n / c + 1)⁻¹ * K ≤ 1 := by
    rw [inv_mul_le_iff₀ hL]
    linarith
  have w621878 : (K + n / c + 1)⁻¹ * (n / c) ≤ 1 := by
    rw [inv_mul_le_iff₀ hL]
    linarith
  refine ⟨hpos, hs.inv, fun i => inv_pos.mpr (hχ i), fun i j => ?_, fun m => ?_⟩
  ·
    rw [← hs.inv.apply i j, hinv, mul_diagonal]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hχ i))]
    calc (K + n / c + 1)⁻¹ * (|B⁻¹ j i| * (χ i)⁻¹)
        ≤ (K + n / c + 1)⁻¹ * (K * (χ i)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w037827 j i)
            (inv_pos.mpr (hχ i)).le) (inv_pos.mpr hL).le
      _ = ((K + n / c + 1)⁻¹ * K) * (χ i)⁻¹ := by ring
      _ ≤ 1 * (χ i)⁻¹ := mul_le_mul_of_nonneg_right w982931 (inv_pos.mpr (hχ i)).le
      _ = (χ i)⁻¹ := one_mul _
  ·
    set y := Q⁻¹ *ᵥ m with hy
    have w508645 : Q *ᵥ y = m := by rw [hy, mulVec_mulVec, mul_nonsing_inv Q hunit, one_mulVec]
    have hP : m ⬝ᵥ Q⁻¹ *ᵥ m = y ⬝ᵥ Q *ᵥ y := by rw [← hy, w508645, dotProduct_comm]
    have hP0 := w790116 y
    have hmi : ∀ i, (χ i)⁻¹ * m i ^ 2 ≤ c⁻¹ * (y ⬝ᵥ Q *ᵥ y) := by
      intro i
      have hcs := w488213 hs w790116 (Pi.single i 1) y
      have h1 : Pi.single i 1 ⬝ᵥ Q *ᵥ y = m i := by rw [single_one_dotProduct, w508645]
      have h2 : Pi.single i 1 ⬝ᵥ Q *ᵥ Pi.single i 1 = Q i i := by
        rw [single_one_dotProduct, mulVec_single_one]
        rfl
      rw [h1, h2] at hcs
      have w421149 : Q i i ≤ χ i / c := by
        rw [le_div_iff₀ hc]
        nlinarith [w023342 i i, le_abs_self (Q i i)]
      rw [inv_mul_le_iff₀ (hχ i)]
      calc m i ^ 2 ≤ Q i i * (y ⬝ᵥ Q *ᵥ y) := hcs
        _ ≤ χ i / c * (y ⬝ᵥ Q *ᵥ y) := mul_le_mul_of_nonneg_right w421149 hP0
        _ = χ i * (c⁻¹ * (y ⬝ᵥ Q *ᵥ y)) := by ring
    have hsum : ∑ i, (χ i)⁻¹ * m i ^ 2 ≤ n / c * (y ⬝ᵥ Q *ᵥ y) := by
      calc ∑ i, (χ i)⁻¹ * m i ^ 2 ≤ ∑ _i : κ, c⁻¹ * (y ⬝ᵥ Q *ᵥ y) :=
            Finset.sum_le_sum fun i _ => hmi i
        _ = n / c * (y ⬝ᵥ Q *ᵥ y) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
          ring
    rw [hP]
    calc (K + n / c + 1)⁻¹ * ∑ i, (χ i)⁻¹ * m i ^ 2
        ≤ (K + n / c + 1)⁻¹ * (n / c * (y ⬝ᵥ Q *ᵥ y)) := by gcongr
      _ = ((K + n / c + 1)⁻¹ * (n / c)) * (y ⬝ᵥ Q *ᵥ y) := by ring
      _ ≤ 1 * (y ⬝ᵥ Q *ᵥ y) := by gcongr
      _ = y ⬝ᵥ Q *ᵥ y := one_mul _

end w810138

