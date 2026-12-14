import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w726307 (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) : z ≠ 0 := by
  intro h
  rw [h, P.v511322] at hz
  exact absurd hz (by norm_num)

private theorem w691349 (hU : w573024) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1)
    (n i : ℤ) : P.v010477 z i (z ^ n) = if i = n then 1 else 0 := by
  have h := hU k F P z (z ^ n) 0 n (max i n + 1) (fun j => if j = n then 1 else 0) hz
    (P.w919951 0) (by omega) (by
      rw [mul_zero, add_zero, Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩) hn)
  by_cases hi : i < n
  · rw [h.1 i hi, ite_eq_right (by omega)]
  · exact h.2 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem w235626 (hU : w573024) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1)
    (i : ℤ) : P.v010477 z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (P.w919951 0) le_rfl
    (by simp)).1 i (lt_add_one i)

private theorem w883889 (hU : w573024) (hO : w402676) (P : w877358 k F)
    {z : F} (hz : P.v121985 z = 1) (f : F) : ∃ m : ℤ, ∀ i < m, P.v010477 z i f = 0 := by
  by_cases hf : f = 0
  · exact ⟨0, fun i _ => hf ▸ w235626 hU P hz i⟩
  · exact ⟨P.v121985 f, (hO k F P z f hz hf).1⟩

private theorem w454434 (hU : w573024) (hO : w402676) (P : w877358 k F) {z : F}
    (hz : P.v121985 z = 1) {φ : F →ₐ[k] LaurentSeries k} (hφ : ∀ f, φ f = P.v891008 z f) (f : F)
    (i : ℤ) : P.v010477 z i f = (φ f).coeff i := by
  obtain ⟨m, hm⟩ := w883889 hU hO P hz f
  have w628890 : (Function.support fun i => P.v010477 z i f).IsPWO := by
    refine Set.IsWF.isPWO (BddBelow.isWF ⟨m, fun j hj => ?_⟩)
    by_contra h
    exact hj (hm j (not_le.mp h))
  rw [hφ, w877358.v891008, dite_eq_left w628890]

private theorem w413815 (hH : w503973) (hU : w573024) (hO : w402676) (P : w877358 k F)
    {z : F} (hz : P.v121985 z = 1) (i : ℤ) (a b : F) :
    P.v010477 z i (a + b) = P.v010477 z i a + P.v010477 z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [w454434 hU hO P hz hφ, map_add, HahnSeries.coeff_add]

private theorem w051152 (hH : w503973) (hU : w573024) (hO : w402676) (P : w877358 k F)
    {z : F} (hz : P.v121985 z = 1) (i : ℤ) (a b : F) :
    P.v010477 z i (a - b) = P.v010477 z i a - P.v010477 z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [w454434 hU hO P hz hφ, map_sub, HahnSeries.coeff_sub]

private theorem w464405 (hH : w503973) (hU : w573024) (hO : w402676)
    (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (i : ℤ) (c : k) (a : F) :
    P.v010477 z i (algebraMap k F c * a) = c * P.v010477 z i a := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [w454434 hU hO P hz hφ]
  rw [map_mul, AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem w984328 (hH : w503973) (hU : w573024) (hO : w402676)
    (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (s : Finset ℤ) (c : ℤ → k) (w : ℤ → F) (i : ℤ) :
    P.v010477 z i (∑ j ∈ s, algebraMap k F (c j) * w j) = ∑ j ∈ s, c j * P.v010477 z i (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [w235626 hU P hz]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, w413815 hH hU hO P hz,
      w464405 hH hU hO P hz, ih]

private theorem w240051 (hU : w573024) (hO : w402676) (P : w877358 k F)
    {z : F} (hz : P.v121985 z = 1) {g : F} (hg : P.v494659 0 g) : P.v010477 z (-1) g = 0 := by
  by_cases hg0 : g = 0
  · rw [hg0]
    exact w235626 hU P hz (-1)
  · exact (hO k F P z g hz hg0).1 (-1) (by have := (P.w428718 hg0).mp hg; omega)

private theorem w083082 (hD : w491458) (P : w877358 k F) {z' : F} (hz' : P.v121985 z' = 1)
    {D' : Derivation k F F} (hD' : D' z' = 1) {f : F} (hf : f ∈ P.R) : D' f ∈ P.R :=
  (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).1.mpr
    (by rw [Derivation.coe_restrictScalars, hD']; exact P.R.one_mem) f hf

private theorem w688642 (hU : w573024) (hD : w491458) (P : w877358 k F)
    {z' : F} (hz' : P.v121985 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (y : F) :
    P.v010477 z' (-1) (D' y) = 0 := by
  have h := (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).2 y (-1)
  simp only [Derivation.coe_restrictScalars, hD', Derivation.zero_apply,
    zero_add] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  rw [← zpow_zero z', w691349 hU P hz']
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [hj]

private theorem w121948 (hU : w573024) (hD : w491458) (P : w877358 k F)
    {z' : F} (hz' : P.v121985 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (z : F) {i : ℤ}
    (hi : i ≠ -1) : P.v010477 z' (-1) (z ^ i * D' z) = 0 := by
  have : CharZero k := (inferInstance : w030724 k F).w734117
  have w713276 : ((i + 1 : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have w487132 : ((i + 1 : ℤ) : F) ≠ 0 := by
    rw [← map_intCast (algebraMap k F)]
    exact (map_ne_zero _).mpr w713276
  have key : z ^ i * D' z = D' ((((i + 1 : ℤ) : k)⁻¹) • z ^ (i + 1)) := by
    rw [D'.map_smul, Derivation.leibniz_zpow, add_sub_cancel_right, Algebra.smul_def, map_inv₀,
      map_intCast, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ w487132, one_mul]
  rw [key]
  exact w688642 hU hD P hz' hD' _

private theorem w392386 (hH : w503973) (hU : w573024) (hO : w402676)
    (hD : w491458) (hM : w458836) (w126389 : w420554) (P : w877358 k F) {z' u : F}
    (hz' : P.v121985 z' = 1) (hu0 : u ≠ 0) (hu : P.v121985 u = 0) {D' : Derivation k F F}
    (hD' : D' z' = 1) : P.v010477 z' (-1) ((z' * u) ^ (-1 : ℤ) * D' (z' * u)) = 1 := by
  have w333658 := w726307 P hz'
  have w020529 : u ∈ P.R := (w126389 k F P u).mpr (Or.inr hu.ge)
  have hdu : P.v494659 0 (D' u) := (w126389 k F P _).mp (w083082 hD P hz' hD' w020529)
  have hiu : P.v494659 0 u⁻¹ := Or.inr (by rw [P.w926864 hM hu0, hu]; norm_num)
  have hreg : P.v494659 0 (D' u * u⁻¹) := by
    have := P.w058150 hM hdu hiu
    rwa [zero_add] at this
  have heq : (z' * u) ^ (-1 : ℤ) * D' (z' * u) = z' ^ (-1 : ℤ) + D' u * u⁻¹ := by
    rw [Derivation.leibniz, hD', smul_eq_mul, smul_eq_mul, mul_one, zpow_neg_one, zpow_neg_one]
    field_simp
    ring
  rw [heq, w413815 hH hU hO P hz', w691349 hU P hz', ite_eq_left rfl,
    w240051 hU hO P hz' hreg, add_zero]

private theorem w447449 (hH : w503973) (hU : w573024) (hO : w402676)
    (hD : w491458) (hM : w458836) (w126389 : w420554) (P : w877358 k F) {z z' : F}
    (hz : P.v121985 z = 1) (hz' : P.v121985 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1)
    (g : F) : P.v010477 z (-1) g = P.v010477 z' (-1) (g * D' z) := by
  obtain ⟨m, hm⟩ := w883889 hU hO P hz g
  obtain ⟨m', w329179, w315080⟩ : ∃ m' : ℤ, m' ≤ m ∧ m' ≤ -1 :=
    ⟨min m (-1), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : F, s = ∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.v010477 z i g) * z ^ i :=
    ⟨_, rfl⟩
  have w890153 : ∀ i, P.v010477 z i s = if i ∈ Finset.Ico m' 0 then P.v010477 z i g else 0 := by
    intro i
    rw [hs, w984328 hH hU hO P hz]
    simp only [w691349 hU P hz, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hh : P.v494659 0 (g - s) := by
    by_cases h0 : g - s = 0
    · exact Or.inl h0
    right
    by_contra hlt
    push Not at hlt
    apply (hO k F P z (g - s) hz h0).2
    rw [w051152 hH hU hO P hz, w890153]
    by_cases hle : m' ≤ P.v121985 (g - s)
    · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hle, hlt⟩), sub_self]
    · rw [ite_eq_right (fun hmem => hle (Finset.mem_Ico.mp hmem).1), hm _ (by omega), sub_zero]
  have w484762 : z ∈ P.R := (w126389 k F P z).mpr (Or.inr (by rw [hz]; norm_num))
  have hDz : P.v494659 0 (D' z) := (w126389 k F P _).mp (w083082 hD P hz' hD' w484762)
  have hreg : P.v494659 0 ((g - s) * D' z) := by
    have := P.w058150 hM hh hDz
    rwa [zero_add] at this
  have w220495 : ∀ i, P.v010477 z' (-1) (z ^ i * D' z) = if (-1 : ℤ) = i then 1 else 0 := by
    intro i
    by_cases hi : i = -1
    · subst hi
      rw [ite_eq_left rfl]
      have w353545 := w726307 P hz'
      have w333658 := w726307 P hz
      have hu0 : z / z' ≠ 0 := div_ne_zero w333658 w353545
      have hu : P.v121985 (z / z') = 0 := by rw [P.w620740 hM w333658 w353545, hz, hz', sub_self]
      have hzu : z' * (z / z') = z := by field_simp
      have := w392386 hH hU hO hD hM w126389 P hz' hu0 hu hD'
      rwa [hzu] at this
    · rw [ite_eq_right (Ne.symm hi)]
      exact w121948 hU hD P hz' hD' z hi
  have hR : g * D' z =
      (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.v010477 z i g) * (z ^ i * D' z)) +
        (g - s) * D' z := by
    have hsum : (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.v010477 z i g) * (z ^ i * D' z)) =
        s * D' z := by
      rw [hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  rw [hR, w413815 hH hU hO P hz', w984328 hH hU hO P hz',
    w240051 hU hO P hz' hreg, add_zero]
  simp only [w220495, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨w315080, by norm_num⟩)]

theorem w822814 : w527882 := by
  intro hH hU hO hD w886360 hFE hM _ hC w126389 _ k F _ _ _ _ Φ P z z' f hz hz'
  have hnc : ∀ c : k, z' ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.v511322] at hz'
      exact absurd hz' (by norm_num)
    · rw [hc, hC k F P c h0] at hz'
      exact absurd hz' (by norm_num)
  obtain ⟨D', hD'⟩ := hFE k F z' hnc
  have hΦ := w886360 k F D' Φ.D z' hD'
  have w333658 : Φ.D z ≠ 0 := Φ.w489988 hC hFE w886360 P hz
  have hmul : Φ.D z = Φ.D z' * D' z := by
    conv_lhs => rw [hΦ]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hDz : D' z ≠ 0 := by
    intro h
    apply w333658
    rw [hmul, h, mul_zero]
  rw [w447449 hH hU hO hD hM w126389 P hz hz' hD' (f / Φ.D z), hmul,
    div_mul_eq_mul_div, mul_div_mul_right _ _ hDz]

end w439130.w902588
