import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

namespace w900686

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem w604381 (P : w877358 k F) (z f : F) {i : ℤ} (h : i < P.v121985 f) :
    P.v010477 z i f = 0 := by
  unfold w877358.v010477
  simp [h]

private theorem w082752 (P : w877358 k F) (z f : F) (i : ℤ) :
    (P.v891008 z f).coeff i = P.v010477 z i f := by
  have hs : (Function.support fun i => P.v010477 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.v121985 f, ?_⟩).isPWO
    intro j hj
    by_contra hlt
    exact hj (w604381 P z f (lt_of_not_ge hlt))
  unfold w877358.v891008
  simp only [hs, ↓reduceDIte]

variable [w030724 k F]

private theorem v976526 (hC : w620385) (P : w877358 k F) : P.v121985 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private theorem w926864 (hC : w620385) (hM : w458836) (P : w877358 k F) {a : F} (ha : a ≠ 0) :
    P.v121985 a⁻¹ = -P.v121985 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, v976526 hC] at h
  omega

private theorem v182947 (hC : w620385) (hM : w458836) (P : w877358 k F) {a : F} (ha : a ≠ 0) :
    ∀ n : ℕ, P.v121985 (a ^ n) = n * P.v121985 a
  | 0 => by simp [v976526 hC]
  | n + 1 => by
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, v182947 hC hM P ha n]
    push_cast
    ring

private theorem w674486 (hC : w620385) (hM : w458836) (P : w877358 k F) {a : F} (ha : a ≠ 0)
    (n : ℤ) : P.v121985 (a ^ n) = n * P.v121985 a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, v182947 hC hM P ha]
  | negSucc n =>
    rw [zpow_negSucc, w926864 hC hM P (pow_ne_zero _ ha), v182947 hC hM P ha, Int.negSucc_eq]
    push_cast
    ring

private theorem w287788 (hH : w503973) (w675665 : w491458) (Φ : Frame k F)
    (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) : Φ.D z ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  have w639332 : ∀ (i : ℤ) (f : F), P.v010477 z i f = (φ f).coeff i := fun i f => by
    rw [hφ, w082752]
  have h1 := (w675665 k F P z (Φ.D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 Φ.x 0
  simp only [Derivation.restrictScalars_apply, Φ.hD, h0, Derivation.zero_apply] at h1
  simp [w639332] at h1

end w900686

open w900686 in
theorem w225292 : w995945 := by
  intro hH _ w675665 _ _ hM hP _ hC hR k F _ _ _ _ Φ P g hg
  unfold Frame.v163401
  have hz : P.v121985 P.v901826 = 1 := by
    have h := hP k F P
    unfold w877358.v901826
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  set z := P.v901826
  have w333658 : z ≠ 0 := fun h => by
    rw [h, P.v511322] at hz
    exact absurd hz (by norm_num)
  have hDz : Φ.D z ≠ 0 := w287788 hH w675665 Φ P hz
  obtain ⟨φ, hφ, w836293⟩ := hH k F P z hz
  set m := P.v121985 g
  have w172296 : z ^ m ≠ 0 := zpow_ne_zero m w333658
  set u := g * (z ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg (inv_ne_zero w172296)
  have hgu : g = u * z ^ m := by rw [hu, mul_assoc, inv_mul_cancel₀ w172296, mul_one]
  have w074567 : P.v121985 u = 0 := by
    rw [hu, hM k F P _ _ hg (inv_ne_zero w172296), w926864 hC hM P w172296, w674486 hC hM P w333658, hz]
    ring
  set Y := (Φ.D z)⁻¹ * Φ.D u / u with w850221
  have hY : -1 < P.v121985 Y := by
    let D' : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
    have hD' : ∀ f, D' f = (Φ.D z)⁻¹ * Φ.D f := fun f => rfl
    have w484762 : D' z ∈ P.R := by
      rw [hD', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have w020529 : u ∈ P.R := (hR k F P u).2 (Or.inr (by rw [w074567]))
    have hdu : D' u ∈ P.R :=
      (w675665 k F P z D' 0 hz (fun c => by simp [hD'])).1.2 w484762 u w020529
    rw [hD'] at hdu
    by_cases h0 : (Φ.D z)⁻¹ * Φ.D u = 0
    · rw [w850221, h0, zero_div, P.v511322]
      norm_num
    · rcases (hR k F P _).1 hdu with h | h
      · exact absurd h h0
      · rw [w850221, div_eq_mul_inv, hM k F P _ _ h0 (inv_ne_zero hu0), w926864 hC hM P hu0, w074567]
        omega
  have hX : Φ.D g / g / Φ.D z = Y + (m : F) * z⁻¹ := by
    rw [w850221]
    conv_lhs => rw [hgu, Derivation.leibniz, Derivation.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    rw [zpow_sub_one₀ w333658]
    field_simp
    ring
  have w639332 : ∀ (i : ℤ) (f : F), P.v010477 z i f = (φ f).coeff i := fun i f => by
    rw [hφ, w082752]
  have hinv : (HahnSeries.single (1 : ℤ) (1 : k))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [w639332, hX, map_add, map_mul, map_inv₀, w836293, hinv, map_intCast, HahnSeries.coeff_add,
    ← w639332, w604381 P z Y hY, zero_add,
    ← map_intCast (HahnSeries.C : k →+* HahnSeries ℤ k), HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

end w439130.w902588
