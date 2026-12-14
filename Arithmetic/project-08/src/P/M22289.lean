module
public import P.M37975

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve


private lemma w702639 {K : Type} [Field K] (φ : K⟦X⟧) (h : constantCoeff φ = 0) :
    trunc 2 φ = Polynomial.C (coeff 1 φ) * Polynomial.X := by
  ext m
  rw [coeff_trunc, Polynomial.coeff_C_mul_X]
  rcases m with _ | _ | m
  · simp [h]
  · simp
  · simp

private lemma w104377 {K : Type} [Field K] {f : K⟦X⟧} (h : constantCoeff f ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K f ≠ 0 := by
  intro h0
  apply h
  have : f = 0 := HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
  simp [this]

open Classical in
private lemma w382484 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) : (w955988 W p T).c₄ = W.c₄ +
      120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) := by
  simp only [w955988, w605643, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  field_simp
  ring

open Classical in
private lemma w465941 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : 1 ≤ p)
    (h : (w955988 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p) :
    w213862 W p T = (w955988 W p T).c₄ ^ 3 / (w955988 W p T).Δ := by
  have hp' : W.Δ ^ p ≠ 0 := pow_ne_zero _ hΔ
  have hD : (w955988 W p T).Δ ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h
    exact hp' h.symm
  have hP : (∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0)) ^ 2 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at h
    exact hp' h.symm
  have w462571 : W.Δ ^ (p - 1) * W.Δ = W.Δ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  unfold w213862 w546650
  rw [← w382484]
  field_simp
  rw [mul_assoc _ (W.Δ ^ (p - 1)), w462571, ← h]
  ring

open Classical in
private lemma w133756 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0)
    (h : (w955988 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p) : (w955988 W p T).Δ ≠ 0 := by
  rintro h0
  rw [h0, zero_mul] at h
  exact pow_ne_zero _ hΔ h.symm

private lemma w009572 (K : Type) [Field K] :
    (w529820 K 1728).c₄ = 1296 ∧ (w529820 K 1728).Δ =
      1259712 * (1 - HahnSeries.ofPowerSeries ℤ K X ^ 2) := by
  refine ⟨?_, ?_⟩ <;>
    simp [w529820, w362772, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      ← HahnSeries.ofPowerSeries_X] <;> ring

private lemma w346138 (K : Type) [Field K] [CharZero K] :
    w420111 (w529820 K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) := by
  have h1 : constantCoeff (1 - X ^ 2 : K⟦X⟧) ≠ 0 := by simp
  have hu := w104377 h1
  have hinv : HahnSeries.ofPowerSeries ℤ K ((1 - X ^ 2)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ K (1 - X ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ h1, map_one])
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨hc, hΔ⟩ := w009572 K
  simp only [map_sub, map_one, map_pow] at hu hinv
  unfold w420111
  rw [hc, hΔ, map_mul, map_pow, map_mul, hinv]
  simp only [map_ofNat, Int.cast_ofNat]
  field_simp
  ring

private lemma w651174 {K : Type} [Field K] [CharZero K] (p : ℕ) (a b : ℤ) (θ' : K)
    (T : (w529820 K 1728).toAffine.Point) (φ C A : K⟦X⟧) (hp : (p : K) ≠ 0)
    (hQ : w213862 (w529820 K 1728) p T =
      (w955988 (w529820 K 1728) p T).c₄ ^ 3 /
        (w955988 (w529820 K 1728) p T).Δ)
    (hD : (w955988 (w529820 K 1728) p T).Δ ≠ 0)
    (hC : (w955988 (w529820 K 1728) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (w955988 (w529820 K 1728) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A)
    (hab : (a : K) ^ 2 + b ^ 2 = p) (w425588 : θ' ^ 2 + 1 = 0)
    (w819175 : constantCoeff C = (a + b * θ') ^ 4 * 1296) (w671926 : constantCoeff A = 0)
    (hrel : (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656)
    (hφ : w614140 p 1728 T φ) : coeff 1 φ * p ^ 2 = (a + b * θ') ^ 4 := by
  obtain ⟨w018247, w208592⟩ := hφ
  obtain ⟨g, hg⟩ := w208592 2
  rw [w702639 φ w018247, w346138] at hg
  have w870431 : 1728 * (w955988 (w529820 K 1728) p T).Δ =
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) := by
    rw [WeierstrassCurve.c_relation, hC, hA, map_sub, map_pow, map_pow]
  have w946606 : w213862 (w529820 K 1728) p T *
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) = 1728 * HahnSeries.ofPowerSeries ℤ K C ^ 3 := by
    rw [← w870431, hQ, hC]
    field_simp
  obtain ⟨A', rfl⟩ := X_dvd_iff.mpr w671926
  have key : (1728 * C ^ 3 - 1728 * (C ^ 3 - (X * A') ^ 2) -
      PowerSeries.C (coeff 1 φ) * (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) * (C ^ 3 - (X * A') ^ 2) :
        K⟦X⟧) =
      (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) ^ 2 * g * (C ^ 3 - (X * A') ^ 2) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sub, map_mul, map_pow, map_ofNat] at hg w946606 ⊢
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Int.cast_ofNat,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hg
    linear_combination (HahnSeries.ofPowerSeries ℤ K C ^ 3 -
      (HahnSeries.ofPowerSeries ℤ K X * HahnSeries.ofPowerSeries ℤ K A') ^ 2) * hg - w946606
  have h3 : (X : K⟦X⟧) ^ 2 * (1728 * A' ^ 2 -
      PowerSeries.C (coeff 1 φ) * (1728 * (1 - X ^ 2)⁻¹) * (C ^ 3 - X ^ 2 * A' ^ 2) -
      X ^ 2 * (1728 * (1 - X ^ 2)⁻¹) ^ 2 * g * (C ^ 3 - X ^ 2 * A' ^ 2)) = 0 := by
    linear_combination key
  have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 X_ne_zero)
  have h5 := congrArg constantCoeff h4
  simp only [map_sub, map_mul, map_pow, constantCoeff_C, constantCoeff_inv, constantCoeff_one,
    constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one,
    mul_one, zero_mul, constantCoeff_zero] at h5
  rw [show constantCoeff (1728 : K⟦X⟧) = 1728 from map_ofNat _ _] at h5
  have w911673 : coeff 1 (X * A') = constantCoeff A' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [w911673] at hrel
  have hκ : ((a : K) + b * θ') ≠ 0 := by
    intro h0
    have hn : ((a : K) + b * θ') * (a - b * θ') = p := by linear_combination hab - (b : K) ^ 2 * w425588
    rw [h0, zero_mul] at hn
    exact hp hn.symm
  have w630840 : constantCoeff C ≠ 0 := by
    rw [w819175]
    exact mul_ne_zero (pow_ne_zero _ hκ) (by norm_num)
  apply mul_left_cancel₀ (show (constantCoeff C ^ 3 * 1296 ^ 4 : K) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ w630840) (by norm_num))
  linear_combination (-(1296 ^ 4 * (p : K) ^ 2) / 1728) * h5 +
    ((p : K) * 1296 ^ 2 * constantCoeff A' + constantCoeff C ^ 2 * 46656) * hrel +
    constantCoeff C ^ 3 * 46656 ^ 2 * w819175

private lemma w896555 (K : Type) [Field K] :
    (w529820 K 0).c₄ = 1296 * HahnSeries.ofPowerSeries ℤ K X ∧ (w529820 K 0).Δ =
      1259712 * (HahnSeries.ofPowerSeries ℤ K X ^ 3 - 1) := by
  refine ⟨?_, ?_⟩ <;>
    simp [w529820, w362772, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      ← HahnSeries.ofPowerSeries_X] <;> ring

private lemma w338424 (K : Type) [Field K] [CharZero K] :
    w420111 (w529820 K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) := by
  have h1 : constantCoeff (1 - X ^ 3 : K⟦X⟧) ≠ 0 := by simp
  have hu := w104377 h1
  have hinv : HahnSeries.ofPowerSeries ℤ K ((1 - X ^ 3)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ K (1 - X ^ 3))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ h1, map_one])
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨hc, hΔ⟩ := w896555 K
  simp only [map_sub, map_one, map_pow] at hu hinv
  have hu' : HahnSeries.ofPowerSeries ℤ K X ^ 3 - 1 ≠ 0 := by
    intro h0
    apply hu
    linear_combination -h0
  unfold w420111
  rw [hc, hΔ, map_mul, map_pow, map_neg, map_mul, hinv]
  simp only [map_ofNat, Int.cast_zero, sub_zero]
  field_simp
  ring

private lemma w355838 {K : Type} [Field K] [CharZero K] (p : ℕ) (a b : ℤ) (θ' : K)
    (T : (w529820 K 0).toAffine.Point) (φ C A : K⟦X⟧) (hp : (p : K) ≠ 0)
    (hQ : w213862 (w529820 K 0) p T =
      (w955988 (w529820 K 0) p T).c₄ ^ 3 /
        (w955988 (w529820 K 0) p T).Δ)
    (hD : (w955988 (w529820 K 0) p T).Δ ≠ 0)
    (hC : (w955988 (w529820 K 0) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (w955988 (w529820 K 0) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A)
    (hab : (a : K) ^ 2 - a * b + b ^ 2 = p) (w425588 : θ' ^ 2 + θ' + 1 = 0)
    (w819175 : constantCoeff C = 0) (w671926 : constantCoeff A = (a + b * θ') ^ 6 * 46656)
    (hrel : (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)
    (hφ : w614140 p 0 T φ) : coeff 1 φ * p ^ 3 = (a + b * θ') ^ 6 := by
  obtain ⟨w018247, w208592⟩ := hφ
  obtain ⟨g, hg⟩ := w208592 2
  rw [w702639 φ w018247, w338424] at hg
  have w870431 : 1728 * (w955988 (w529820 K 0) p T).Δ =
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) := by
    rw [WeierstrassCurve.c_relation, hC, hA, map_sub, map_pow, map_pow]
  have w946606 : w213862 (w529820 K 0) p T *
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) = 1728 * HahnSeries.ofPowerSeries ℤ K C ^ 3 := by
    rw [← w870431, hQ, hC]
    field_simp
  obtain ⟨C', rfl⟩ := X_dvd_iff.mpr w819175
  have key : (1728 * (X * C') ^ 3 -
      PowerSeries.C (coeff 1 φ) * (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) * ((X * C') ^ 3 - A ^ 2) :
        K⟦X⟧) =
      (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) ^ 2 * g * ((X * C') ^ 3 - A ^ 2) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat] at hg w946606 ⊢
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Int.cast_zero, sub_zero,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hg
    linear_combination ((HahnSeries.ofPowerSeries ℤ K X * HahnSeries.ofPowerSeries ℤ K C') ^ 3 -
      HahnSeries.ofPowerSeries ℤ K A ^ 2) * hg - w946606
  have h3 : (X : K⟦X⟧) ^ 3 * (1728 * C' ^ 3 -
      PowerSeries.C (coeff 1 φ) * -(1728 * (1 - X ^ 3)⁻¹) * (X ^ 3 * C' ^ 3 - A ^ 2) -
      X ^ 3 * (-(1728 * (1 - X ^ 3)⁻¹)) ^ 2 * g * (X ^ 3 * C' ^ 3 - A ^ 2)) = 0 := by
    linear_combination key
  have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 X_ne_zero)
  have h5 := congrArg constantCoeff h4
  simp only [mul_neg, neg_mul, sub_neg_eq_add, even_two, Even.neg_pow, map_sub, map_add, map_mul,
    map_pow, constantCoeff_C, constantCoeff_inv, constantCoeff_one, constantCoeff_X, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one, mul_one, zero_mul,
    zero_sub, neg_zero, constantCoeff_zero] at h5
  rw [show constantCoeff (1728 : K⟦X⟧) = 1728 from map_ofNat _ _] at h5
  have w911673 : coeff 1 (X * C') = constantCoeff C' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [w911673] at hrel
  have hκ : ((a : K) + b * θ') ≠ 0 := by
    intro h0
    have hn : ((a : K) + b * θ') * (a - b - b * θ') = p := by
      linear_combination hab - (b : K) ^ 2 * w425588
    rw [h0, zero_mul] at hn
    exact hp hn.symm
  have w767234 : constantCoeff A ≠ 0 := by
    rw [w671926]
    exact mul_ne_zero (pow_ne_zero _ hκ) (by norm_num)
  apply mul_left_cancel₀ (show (constantCoeff A ^ 2 * 46656 ^ 3 : K) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ w767234) (by norm_num))
  linear_combination (-(46656 ^ 3 * (p : K) ^ 3) / 1728) * h5 +
    (((p : K) * 46656 * constantCoeff C') ^ 2 +
      (p : K) * 46656 * constantCoeff C' * (constantCoeff A * 1296) +
      (constantCoeff A * 1296) ^ 2) * hrel +
    constantCoeff A ^ 2 * 1296 ^ 3 * w671926

theorem w171908 : w891483 := by
  intro w946606 w089491 K _ _ p j₀ a b l θ T x₁ w777010 φ hp w729210 w691869 hT hx₁ hxl w836948 hφ
  obtain ⟨C, A, θ', hC, hA, w869464⟩ := w089491 K p j₀ a b l θ T x₁ w777010 hp w729210 w691869 hT hx₁ hxl w836948
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have w859421 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases w869464 with ⟨rfl, w425588, w819175, w671926, hrel⟩ | ⟨rfl, w425588, w819175, w671926, hrel⟩
  · have hΔ : (w529820 K 1728).Δ ≠ 0 := by
      rw [(w009572 K).2]
      refine mul_ne_zero (by norm_num) ?_
      have := w104377 (K := K) (f := 1 - X ^ 2) (by simp)
      simpa using this
    have hV := w946606 (LaurentSeries K) (w529820 K 1728) p T hΔ hp w729210 hT
    have hab : a ^ 2 + b ^ 2 = (p : ℤ) := by
      rcases w691869.1 with ⟨_, _, h, _⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    refine ⟨a, b, θ', Or.inl ⟨rfl, w425588, hab, ?_⟩⟩
    exact w651174 p a b θ' T φ C A w859421 (w465941 _ p T hΔ hp.one_lt.le hV)
      (w133756 _ p T hΔ hV) hC hA (by exact_mod_cast hab) w425588 w819175 w671926 hrel hφ
  · have hΔ : (w529820 K 0).Δ ≠ 0 := by
      rw [(w896555 K).2]
      refine mul_ne_zero (by norm_num) ?_
      have := w104377 (K := K) (f := X ^ 3 - 1) (by simp)
      simpa using this
    have hV := w946606 (LaurentSeries K) (w529820 K 0) p T hΔ hp w729210 hT
    have hab : a ^ 2 - a * b + b ^ 2 = (p : ℤ) := by
      rcases w691869.1 with ⟨h, _⟩ | ⟨_, _, h, _⟩
      · norm_num at h
      · exact h
    refine ⟨a, b, θ', Or.inr ⟨rfl, w425588, hab, ?_⟩⟩
    exact w355838 p a b θ' T φ C A w859421 (w465941 _ p T hΔ hp.one_lt.le hV)
      (w133756 _ p T hΔ hV) hC hA (by exact_mod_cast hab) w425588 w819175 w671926 hrel hφ

end w387988
