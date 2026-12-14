import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma w082752 (P : w877358 k F) (z f : F) (i : ℤ) :
    (P.v891008 z f).coeff i = P.v010477 z i f := by
  have hsupp : (Function.support fun i => P.v010477 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.v121985 f, fun j hj => ?_⟩).isPWO
    by_contra hlt
    exact hj (by simp [w877358.v010477, lt_of_not_ge hlt])
  simp only [w877358.v891008, hsupp, ↓reduceDIte]

private lemma v976526 (hC : w620385) [w030724 k F] (P : w877358 k F) : P.v121985 (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma w926864 (hM : w458836) (hC : w620385) [w030724 k F] (P : w877358 k F) {a : F}
    (ha : a ≠ 0) : P.v121985 a⁻¹ = -P.v121985 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, v976526 hC] at h
  omega

private lemma v755959 (hM : w458836) (hC : w620385) [w030724 k F] (P : w877358 k F) {a : F}
    (ha : a ≠ 0) : P.v121985 (-a) = P.v121985 a := by
  have h1 : P.v121985 (-1 : F) = 0 := by
    simpa using hC k F P (-1) (neg_ne_zero.mpr one_ne_zero)
  have h := hM k F P (-1) a (neg_ne_zero.mpr one_ne_zero) ha
  rw [neg_one_mul, h1, zero_add] at h
  exact h

private lemma v994837 (hM : w458836) (hA : w290944) (hC : w620385) [w030724 k F] (P : w877358 k F)
    {a : F} {c : k} (h : P.v494659 1 (a - algebraMap k F c)) : P.val a = c := by
  have hex : ∃ c : k, P.v494659 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hc' := Classical.choose_spec hex
  have w573381 : P.val a = Classical.choose hex := by simp only [w877358.val, hex, ↓reduceDIte]
  rw [w573381]
  set c' := Classical.choose hex
  have hneg : P.v494659 1 (-(a - algebraMap k F c)) := by
    rcases h with h | h
    · left; rw [h, neg_zero]
    · by_cases h0 : a - algebraMap k F c = 0
      · left; rw [h0, neg_zero]
      · right; rwa [v755959 hM hC P h0]
  have hsum := hA k F P 1 _ _ hc' hneg
  have heq : a - algebraMap k F c' + -(a - algebraMap k F c) = algebraMap k F (c - c') := by
    rw [map_sub]; ring
  rw [heq] at hsum
  by_contra w713276
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr (Ne.symm w713276)
  rcases hsum with h0 | h0
  · exact hd ((map_eq_zero_iff _ (algebraMap k F).injective).mp h0)
  · rw [hC k F P _ hd] at h0
    omega

private lemma w187840 (hP : w478370) [w030724 k F] (P : w877358 k F) : P.v121985 P.v901826 = 1 := by
  have hex := hP k F P
  simp only [w877358.v901826, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma w414841 (hE : w503973) [w030724 k F] (P : w877358 k F) {z : F} (hz : P.v121985 z = 1)
    (i : ℤ) (f g : F) (c : k) :
    P.v010477 z i (f + g) = P.v010477 z i f + P.v010477 z i g ∧
      P.v010477 z i (algebraMap k F c * f) = c * P.v010477 z i f := by
  obtain ⟨φ, hφ, -⟩ := hE k F P z hz
  refine ⟨?_, ?_⟩
  · rw [← w082752, ← w082752, ← w082752, ← hφ, ← hφ, ← hφ, map_add,
      HahnSeries.coeff_add]
  · rw [← w082752, ← w082752, ← hφ, ← hφ, map_mul, AlgHom.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma w235626 (hE : w503973) [w030724 k F] (P : w877358 k F) {z : F} (hz : P.v121985 z = 1)
    (i : ℤ) : P.v010477 z i 0 = 0 := by
  have h := (w414841 hE P hz i 0 0 0).1
  rw [add_zero] at h
  simpa using h

private lemma w481346 (hE : w503973) [w030724 k F] (P : w877358 k F) {z : F}
    (hz : P.v121985 z = 1) : z ≠ 0 := by
  rintro rfl
  obtain ⟨φ, -, h1⟩ := hE k F P 0 hz
  rw [map_zero] at h1
  have := congrArg (fun s : LaurentSeries k => s.coeff 1) h1
  simp at this

theorem w152702 : w880170 := by
  intro hE _ hU hR hK hM hA hC _ hV hP
  refine ⟨?_, ?_, ?_⟩
  · intro k F _ _ _ _ Φ P f g c
    have hz := w187840 hP P
    refine ⟨?_, ?_⟩
    · simp only [Frame.v163401, add_div]
      exact (w414841 hE P hz _ _ _ 0).1
    · simp only [Frame.v163401, mul_div_assoc]
      exact (w414841 hE P hz _ _ 0 c).2
  · intro k F _ _ _ _ Φ P f hf
    have hz := w187840 hP P
    simp only [Frame.v163401]
    rw [hK k F Φ P _ hz, neg_neg] at hf
    by_cases hg : f / Φ.D P.v901826 = 0
    · rw [hg]; exact w235626 hE P hz _
    · have w029106 : f ≠ 0 := fun h => hg (by rw [h, zero_div])
      have hD0 : Φ.D P.v901826 ≠ 0 := fun h => hg (by rw [h, div_zero])
      have w472461 : P.v121985 (f / Φ.D P.v901826) = P.v121985 f - P.v121985 (Φ.D P.v901826) := by
        rw [div_eq_mul_inv, hM k F P _ _ w029106 (inv_ne_zero hD0), w926864 hM hC P hD0]; ring
      have hle : P.v121985 (Φ.D P.v901826) ≤ P.v121985 f := hf.resolve_left w029106
      simp only [w877358.v010477]
      simp [show (-1 : ℤ) < P.v121985 (f / Φ.D P.v901826) by omega]
  · intro k F _ _ _ _ Φ P z f hz hf
    have w333658 := w187840 hP P
    have w260390 := w481346 hE P hz
    have hres : Φ.v163401 P f = P.v010477 z (-1) (f / Φ.D z) := hR k F Φ P _ _ f w333658 hz
    rw [hres, show f * z / Φ.D z = f / Φ.D z * z by ring]
    rw [hK k F Φ P z hz, neg_neg] at hf
    set g := f / Φ.D z with w799495
    by_cases hg : g = 0
    · rw [hg, w235626 hE P hz, zero_mul]
      exact (v994837 hM hA hC P (c := 0) (by left; simp)).symm
    · have w029106 : f ≠ 0 := fun h => hg (by rw [w799495, h, zero_div])
      have hD0 : Φ.D z ≠ 0 := fun h => hg (by rw [w799495, h, div_zero])
      have w472461 : P.v121985 g = P.v121985 f - P.v121985 (Φ.D z) := by
        rw [w799495, div_eq_mul_inv, hM k F P _ _ w029106 (inv_ne_zero hD0), w926864 hM hC P hD0]; ring
      have hle : P.v121985 (Φ.D z) - 1 ≤ P.v121985 f := hf.resolve_left w029106
      have w101753 : P.v494659 0 (g * z) := by
        right; rw [hM k F P _ _ hg w260390, hz]; omega
      set c := P.val (g * z) with w839225
      have h1 := hV k F P _ w101753
      rw [← w839225] at h1
      have w035530 : P.v494659 0 ((g * z - algebraMap k F c) * z⁻¹) := by
        by_cases h0 : g * z - algebraMap k F c = 0
        · left; rw [h0, zero_mul]
        · right
          rw [hM k F P _ _ h0 (inv_ne_zero w260390), w926864 hM hC P w260390, hz]
          have := h1.resolve_left h0
          omega
      have hsplit : g = (∑ i ∈ Finset.Ico (-1 : ℤ) 0, algebraMap k F ((fun _ => c) i) * z ^ i) +
          z ^ (0 : ℤ) * ((g * z - algebraMap k F c) * z⁻¹) := by
        have : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
        rw [this, Finset.sum_singleton, zpow_neg_one, zpow_zero]
        field_simp
        ring
      have := (hU k F P z g _ (-1) 0 (fun _ => c) hz w035530 (by norm_num) hsplit).2 (-1)
        (by simp)
      exact this

end w439130.w902588
