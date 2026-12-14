import P.M21390
import P.M33800

namespace w439130.D
open Polynomial

private theorem w410248 : w400139.Monic := monic_X_pow_sub_C _ two_ne_zero

private theorem w637922 : w400139.natDegree = 2 := natDegree_X_pow_sub_C

private theorem w104349 {K : Type} [Field K] (i : Fin 2) (G : (w387038 K)[X]) (n : ℕ) :
    (w269440 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  unfold w269440
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem w145373 (n : ℕ) : w400139.coeff n =
    if n = 2 then 1 else if n = 0 then -(MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6) else 0 := by
  simp only [w400139, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> first | omega | simp_all

private theorem w275982 : w900527 w400139 1 0 0 = C (-(6 * MvPolynomial.X 0 ^ 5) : w387038 ℚ) := by
  ext n : 1
  simp only [w900527, map_one, one_mul, map_zero, zero_mul, add_zero, w104349, coeff_C, w145373]
  split_ifs <;> subst_vars <;> simp_all [Derivation.leibniz_pow]

private theorem w253645 (c : w387038 ℚ) : v163401 w400139 (C c) = c ^ 2 := by
  unfold v163401
  rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' w410248).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim, w637922]

private theorem w996058 :
    MvPolynomial.eval ![0, 1] (v163401 w400139 (derivative w400139)) = 4 := by
  unfold v163401
  rw [w662468 (MvPolynomial.eval ![(0 : ℚ), 1]) w410248]
  have w428092 : w400139.map (MvPolynomial.eval ![(0 : ℚ), 1]) = X ^ 2 - C (-1 : ℚ) := by
    simp [w400139]
  have w179468 : (derivative w400139).map (MvPolynomial.eval ![(0 : ℚ), 1]) = C 2 * X := by
    rw [← derivative_map, w428092]
    simp
    rw [one_add_one_eq_two]
    exact (map_ofNat C 2).symm
  rw [w428092, w179468]
  have hP : (X ^ 2 - C (-1 : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hP0 : (X ^ 2 - C (-1 : ℚ)) ≠ 0 := hP.ne_zero
  have hdim : (AdjoinRoot.powerBasis hP0).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have w432456 : Algebra.norm ℚ (AdjoinRoot.root (X ^ 2 - C (-1 : ℚ))) = 1 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hP0)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hP0, hP.leadingCoeff, inv_one, map_one, mul_one, hdim] at h
    rw [h]
    simp
  have hfin : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (-1 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hP0).finrank, hdim]
  rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
    w432456, hfin]
  norm_num

theorem w163411 : w502471 := by
  refine ⟨by norm_num, le_rfl, ⟨w410248, w637922, ?_⟩, MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · intro i hi
    rw [w145373]
    interval_cases i
    · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 6).sub (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 6)).neg
    · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact MvPolynomial.isHomogeneous_zero (Fin 2) ℚ _
    · rw [ite_eq_left rfl]
      exact MvPolynomial.isHomogeneous_one (Fin 2) ℚ
  ·
    set w340002 := AlgebraicClosure ℚ
    have hG : w400139.map (MvPolynomial.map (algebraMap ℚ w340002)) =
        X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) w340002)) := by
      simp [w400139]
    rw [hG]
    have w295639 : (X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) w340002))).Monic :=
      monic_X_pow_sub_C _ two_ne_zero
    by_contra hn
    obtain ⟨c₁, c₂, h0, h1⟩ := (w295639.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_X_pow_sub_C).1 hn
    simp only [coeff_sub, coeff_X_pow, coeff_C] at h0 h1
    norm_num at h0 h1
    have hc : c₂ = -c₁ := by linear_combination -h1
    subst hc
    have hsq : (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) w340002) = c₁ * c₁ := by
      linear_combination -h0
    let ψ : MvPolynomial (Fin 2) w340002 →+* w340002[X] := (MvPolynomial.aeval (![X, 1] : Fin 2 → w340002[X])).toRingHom
    have hψ := congrArg ψ hsq
    simp only [map_sub, map_pow, map_mul] at hψ
    have w966046 : ψ (MvPolynomial.X 0) = X := by simp [ψ]
    have hX1 : ψ (MvPolynomial.X 1) = 1 := by simp [ψ]
    rw [w966046, hX1, one_pow] at hψ
    have w827350 : Squarefree (X ^ 6 - C (1 : w340002)) :=
      (separable_X_pow_sub_C (1 : w340002) (by norm_num) one_ne_zero).squarefree
    have hu : IsUnit (ψ c₁) := w827350 _ ⟨1, by rw [map_one, ← hψ, mul_one]⟩
    have w795580 := natDegree_eq_zero_of_isUnit (hψ ▸ hu.mul hu : IsUnit (X ^ 6 - (1 : w340002[X])))
    rw [← map_one C, natDegree_X_pow_sub_C] at w795580
    exact absurd w795580 (by norm_num)
  ·
    intro h hΔ hΦ
    rw [w275982, w253645] at hΦ
    have w763155 : h ∣ MvPolynomial.X 0 ^ 10 := by
      have w859713 : (-(6 * MvPolynomial.X 0 ^ 5) : w387038 ℚ) ^ 2 = MvPolynomial.C (36 : ℚ) * MvPolynomial.X 0 ^ 10 := by
        rw [map_ofNat]; ring
      rw [w859713] at hΦ
      have w904397 : IsUnit (MvPolynomial.C (36 : ℚ) : w387038 ℚ) :=
        IsUnit.of_mul_eq_one (MvPolynomial.C (1 / 36 : ℚ)) (by rw [← map_mul]; norm_num)
      exact (w904397.dvd_mul_left).1 hΦ
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow MvPolynomial.X_prime 10).1 w763155
    have w767044 : h ≠ 0 := by
      rintro rfl
      have := zero_dvd_iff.1 w763155
      exact pow_ne_zero 10 (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have w795580 : h.totalDegree + (u : w387038 ℚ).totalDegree = 0 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain w767044 u.ne_zero, hu, pow_zero,
          MvPolynomial.totalDegree_one]
      omega
    · exfalso
      have hX : (MvPolynomial.X 0 : w387038 ℚ) ∣ v163401 w400139 (derivative w400139) := by
        refine dvd_trans ?_ hΔ
        refine ⟨MvPolynomial.X 0 ^ (i - 1) * ((u⁻¹ : (w387038 ℚ)ˣ) : w387038 ℚ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, ← hu, mul_assoc, Units.mul_inv, mul_one]
      have := map_dvd (MvPolynomial.eval ![(0 : ℚ), 1]) hX
      rw [w996058] at this
      simp at this

end w439130.D
