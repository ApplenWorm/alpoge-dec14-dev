import Mathlib
import P.M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w909603 {n : Type} [Fintype n] {H z : Matrix n n ℝ}
    (hH : H.PosDef) (hz : zᵀ * H = H * z) (v : n → ℝ) (h : z *ᵥ (z *ᵥ v) = 0) :
    z *ᵥ v = 0 := by
  by_contra w713276
  have hpos := hH.dotProduct_mulVec_pos w713276
  have w579418 : star (z *ᵥ v) ⬝ᵥ H *ᵥ (z *ᵥ v) = 0 := by
    rw [star_trivial, mulVec_mulVec, ← hz, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, h, zero_dotProduct]
  linarith

private lemma w968370 {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (M : Matrix n n ℝ)
    (h : z * (z * M) = 0) : z * M = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  apply w909603 hH hz
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, h, Matrix.zero_mulVec]

private lemma w220077 {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (k : ℕ) (M : Matrix n n ℝ)
    (h : z ^ (k + 1) * M = 0) : z * M = 0 := by
  induction k generalizing M with
  | zero => simpa using h
  | succ k ih =>
    apply w968370 hH hz
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact h

theorem w079355 : w800264 := by
  intro g J L w513829 w217862 w148330 w504272 z hz
  obtain ⟨w811480, w042980⟩ := Submodule.mem_inf.mp hz
  have hanti : z * J + J * z = 0 := by simpa [pp] using w042980
  have hzJ : z * J = -(J * z) := eq_neg_of_add_eq_zero_left hanti
  obtain ⟨w303204, -, hH⟩ := w513829
  have w547274 : zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = (-(Matrix.J (Fin g) ℝ * J)) * z := by
    have w551791 : zᵀ * Matrix.J (Fin g) ℝ = -(Matrix.J (Fin g) ℝ * z) :=
      eq_neg_of_add_eq_zero_left (w217862 z w811480)
    calc zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = -((zᵀ * Matrix.J (Fin g) ℝ) * J) := by
          rw [mul_neg, mul_assoc]
      _ = Matrix.J (Fin g) ℝ * (z * J) := by rw [w551791, neg_mul, neg_neg, mul_assoc]
      _ = (-(Matrix.J (Fin g) ℝ * J)) * z := by rw [hzJ, mul_neg, neg_mul, mul_assoc]
  have w208471 : ∀ m : ℕ, J * z ^ (m + 1) ∈ L := by
    intro m
    induction m with
    | zero =>
      have w117673 : J * z ^ (0 + 1) = (1 / 2 : ℝ) • (J * z - z * J) := by
        rw [hzJ, zero_add, pow_one]
        module
      rw [w117673]
      exact L.smul_mem _ (w504272 z w811480)
    | succ m ih =>
      have hright : (J * z ^ (m + 1)) * z = J * z ^ (m + 1 + 1) := by
        rw [mul_assoc, ← pow_succ]
      have hleft : z * (J * z ^ (m + 1)) = -(J * z ^ (m + 1 + 1)) := by
        rw [← mul_assoc, hzJ, neg_mul, mul_assoc, ← pow_succ']
      have w117673 : J * z ^ (m + 1 + 1) =
          (1 / 2 : ℝ) • ((J * z ^ (m + 1)) * z - z * (J * z ^ (m + 1))) := by
        rw [hright, hleft]
        module
      rw [w117673]
      exact L.smul_mem _ (w148330 _ ih z w811480)
  have w488003 : Commute J (z * z) := by
    show J * (z * z) = z * z * J
    rw [mul_assoc z z J, hzJ, mul_neg, ← mul_assoc z J z, hzJ, neg_mul, neg_neg, mul_assoc]
  have hodd : ∀ n : ℕ, z * (z * z) ^ (n + 1) ∈ w162415 (L : Set (v460876 g ℝ)) := by
    intro n
    set W := (z * z) ^ (n + 1) with hW
    have w550566 : Commute J W := w488003.pow_right _
    have w937041 : Commute z W := ((Commute.refl z).mul_right (Commute.refl z)).pow_right _
    have w144036 : J * W ∈ L := by
      have w354342 : W = z ^ (2 * n + 1 + 1) := by
        rw [hW, ← sq, ← pow_mul]
        congr 1
      rw [w354342]
      exact w208471 _
    have w211231 : J * z ∈ L := by simpa using w208471 0
    have w623877 : (J * W) * (J * z) = -(z * W) := by
      calc (J * W) * (J * z) = J * (W * J) * z := by simp only [mul_assoc]
        _ = (J * J) * (W * z) := by rw [← w550566.eq]; simp only [mul_assoc]
        _ = -(z * W) := by rw [w303204, neg_one_mul, ← w937041.eq]
    have w522194 : (J * z) * (J * W) = z * W := by
      calc (J * z) * (J * W) = J * (z * J) * W := by simp only [mul_assoc]
        _ = -((J * J) * (z * W)) := by rw [hzJ]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = z * W := by rw [w303204, neg_one_mul, neg_neg]
    have w969017 : z * W = (-1 / 2 : ℝ) • ((J * W) * (J * z) - (J * z) * (J * W)) := by
      rw [w623877, w522194]
      module
    rw [w969017]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J * W, w144036, J * z, w211231, rfl⟩)
  have w724196 : ∀ s : Polynomial ℝ,
      z * ((z * z) * Polynomial.aeval (z * z) s) ∈ w162415 (L : Set (v460876 g ℝ)) := by
    intro s
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← pow_succ']
    exact Submodule.smul_mem _ _ (hodd i)
  have hint : IsIntegral ℝ (z * z) := IsIntegral.of_finite ℝ (z * z)
  obtain ⟨q, hpq, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (minpoly.ne_zero hint) 0
  have w190203 : q.coeff 0 ≠ 0 := by
    rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
    exact hq
  have w159613 : (z * z) ^ Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)) *
      Polynomial.aeval (z * z) q = 0 := by
    have := minpoly.aeval ℝ (z * z)
    rw [hpq] at this
    simpa using this
  set Q := Polynomial.aeval (z * z) q with w880091
  have w500641 : z * Q = 0 := by
    apply w220077 hH w547274 (2 * Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)))
    rw [pow_succ', pow_mul, sq, mul_assoc, w159613, mul_zero]
  have hQ : Q = (z * z) * Polynomial.aeval (z * z) (Polynomial.divX q) +
      algebraMap ℝ (v460876 g ℝ) (q.coeff 0) := by
    rw [w880091]
    nth_rewrite 1 [← Polynomial.X_mul_divX_add q]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have hsum : z * ((z * z) * Polynomial.aeval (z * z) (Polynomial.divX q)) =
      -(q.coeff 0 • z) := by
    rw [hQ, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at w500641
    exact eq_neg_of_add_eq_zero_left w500641
  have hzeq : z = (-(q.coeff 0)⁻¹) • (z * ((z * z) *
      Polynomial.aeval (z * z) (Polynomial.divX q))) := by
    rw [hsum, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ w190203, one_smul]
  rw [hzeq]
  exact Submodule.smul_mem _ _ (w724196 _)

end w810138.w468798
