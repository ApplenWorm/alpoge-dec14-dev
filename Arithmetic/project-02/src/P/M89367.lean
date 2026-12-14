import P.M32220

namespace w439130.w902588.w048781.w848361

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem w819745 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) : z ≠ 0 := by
  intro h
  have h1 := congrArg (fun s : LaurentSeries k => s.coeff 1) hz
  simp [h] at h1

theorem w377471 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (m i : ℤ) :
    (φ (z ^ m)).coeff i = if i = m then 1 else 0 := by
  rw [map_zpow₀, hz, ← RatFunc.single_zpow, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem w128595 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (m : ℕ) (i : ℤ) :
    (φ (z ^ m)).coeff i = if i = m then 1 else 0 := by
  rw [← zpow_natCast, w377471 φ hz]

theorem w432671 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (x : F) (m i : ℤ) :
    (φ (x * z ^ m)).coeff i = (φ x).coeff (i - m) := by
  rw [map_mul, map_zpow₀, hz, ← RatFunc.single_zpow, HahnSeries.coeff_mul_single, mul_one]

theorem w984855 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (x : F) (m i : ℤ) :
    (φ (z ^ m * x)).coeff i = (φ x).coeff (i - m) := by
  rw [mul_comm, w432671 φ hz]

theorem w075335 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (x : F) (m : ℕ) (i : ℤ) :
    (φ (z ^ m * x)).coeff i = (φ x).coeff (i - m) := by
  rw [← zpow_natCast, w984855 φ hz]

theorem w754590 (φ : F →ₐ[k] LaurentSeries k) (c : k) (y : F) (i : ℤ) :
    (φ (c • y)).coeff i = c * (φ y).coeff i := by
  have h : algebraMap k (LaurentSeries k) c = HahnSeries.single (0 : ℤ) c := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, h, HahnSeries.coeff_single_mul, sub_zero]

variable (P : w877358 k F)

theorem w736475 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {x : F} (n : ℤ) (h : ∀ i < n, (φ x).coeff i = 0) : ∃ r ∈ P.R, x = z ^ n * r := by
  have w333658 := w819745 φ hz
  refine ⟨x * z ^ (-n), (hR _).2 fun i hi => ?_, ?_⟩
  · rw [w432671 φ hz]
    exact h _ (by omega)
  · rw [zpow_neg]
    field_simp

theorem w807520 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {r : F} (hr : r ∈ P.R) {n i : ℤ} (hi : i < n) : (φ (z ^ n * r)).coeff i = 0 := by
  rw [w984855 φ hz]
  exact (hR r).1 hr _ (by omega)

theorem w610644 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {x : F} (hx : x ∈ P.R) (K : ℕ) :
    ∃ r ∈ P.R, x = ∑ j ∈ Finset.range K, (φ x).coeff j • z ^ j + z ^ K * r := by
  obtain ⟨r, hr, he⟩ := w736475 P φ hz hR (x := x - ∑ j ∈ Finset.range K,
    (φ x).coeff j • z ^ j) K (fun i hi => by
      rw [map_sub, HahnSeries.coeff_sub, map_sum, HahnSeries.coeff_sum]
      simp only [w754590, w128595 φ hz, mul_ite,
        mul_one, mul_zero]
      by_cases h0 : 0 ≤ i
      · have hmem : i.toNat ∈ Finset.range K := Finset.mem_range.2 (by omega)
        rw [Finset.sum_eq_single_of_mem i.toNat hmem (fun b _ hb => ite_eq_right_iff.2 (fun h => by omega)),
          ite_eq_left_iff.2 (fun h => absurd (by omega) h), Int.toNat_of_nonneg h0, sub_self]
      · rw [(hR x).1 hx i (by omega), Finset.sum_eq_zero (fun b _ => ite_eq_right_iff.2 (fun h => by omega)),
          sub_zero])
  refine ⟨r, hr, ?_⟩
  rw [zpow_natCast] at he
  rw [← he]
  ring

end w439130.w902588.w048781.w848361
