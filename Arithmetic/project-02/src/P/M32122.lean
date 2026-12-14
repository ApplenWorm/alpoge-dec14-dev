module
public import P.M81500

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

theorem w576185 {u : K} (hu : η.v024771 u) {n : ℕ} (hn : η.v838020 ≤ n)
    (h : ∀ j, j < η.v838020 → w085742 l (((n.factorial : F)⁻¹) • η.w021049 (u ^ (j + 1)))) :
    u ∈ η.v942309 l := by
  have hP := w802296 (η := η) u
  have w795580 := w943751 (η := η) u
  have key : ∀ j, j ≤ η.v838020 → aeval η.T ((η.v167555 u).coeff (η.v838020 - j)) ∈ η.v942309 l := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Nat.sub_zero, ← w795580, hP.coeff_natDegree, map_one]
        exact one_mem _
      obtain ⟨m, hm⟩ : j ∣ n.factorial := Nat.dvd_factorial hj0 (hj.trans hn)
      have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => Nat.factorial_ne_zero n (by simp [hm, h0])
      have w853608 : (j : F) ≠ 0 := Nat.cast_ne_zero.2 hj0.ne'
      have h1 : C (m : F) * C ((n.factorial : F)⁻¹) * C (j : F) = 1 := by
        rw [← C_mul, ← C_mul, ← C_1, hm]
        congr 1
        push_cast
        field_simp
      have heq : (η.v167555 u).coeff (η.v838020 - j) = -(m : F[X]) * ∑ i ∈ Finset.range j,
          (η.v167555 u).coeff (η.v838020 - i) * ((n.factorial : F)⁻¹ • η.w021049 (u ^ (j - i))) := by
        simp_rw [mul_smul_comm, ← Finset.smul_sum, hu.w983022 hj, smul_eq_C_mul,
          ← C_eq_natCast]
        linear_combination (-(η.v167555 u).coeff (η.v838020 - j)) * h1
      rw [heq, map_mul, map_neg, map_natCast, map_sum]
      refine mul_mem (neg_mem (natCast_mem _ _)) (sum_mem fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [map_mul]
      refine mul_mem (ih i hi (by omega)) (w708562 ?_)
      have := h (j - i - 1) (by omega)
      rwa [show j - i - 1 + 1 = j - i by omega] at this
  refine w228344.2 ⟨η.v167555 u, hP, fun k => ?_, hu.w140837⟩
  rcases le_or_gt k η.v838020 with hk | hk
  · have := key (η.v838020 - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at this
    exact w732348 this
  · rw [coeff_eq_zero_of_natDegree_lt (w795580 ▸ hk)]
    intro i
    simp

theorem w044594 {u : K} (hu : u ∈ η.v942309 l) {c : F} (hc0 : c ≠ 0) (hc : l.valuation F c ≤ 1)
    {n : ℕ} (hn : η.v838020 ≤ n)
    (h : ∀ j, j < η.v838020 → w085742 l (((n.factorial : F) * c ^ n)⁻¹ • η.w021049 (u ^ (j + 1)))) :
    c⁻¹ • u ∈ η.v942309 l := by
  have hu' := w205679 hu
  refine w576185 (IsIntegral.smul c⁻¹ hu') hn fun j hj => ?_
  rw [_root_.smul_pow, w071165 (hu'.pow _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hf : ((j + 1 + k).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have heq : ((j + 1 + k).factorial : F)⁻¹ • (c⁻¹ ^ (j + 1) • η.w021049 (u ^ (j + 1))) =
      c ^ k • ((((j + 1 + k).factorial : F) * c ^ (j + 1 + k))⁻¹ • η.w021049 (u ^ (j + 1))) := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [pow_add c (j + 1) k, inv_pow]
    field_simp
  rw [heq]
  refine w732348 (η := η) ?_
  rw [map_smul]
  exact w613927 (by rw [map_pow]; exact pow_le_one' hc _) (w708562 (h j hj))

end Frame

end w439130.w250134
