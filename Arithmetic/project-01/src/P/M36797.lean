import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.V.w858550

variable {w131897 : Type} [Field w131897] (d e : Derivation ℤ (RatFunc w131897) (RatFunc w131897))

theorem w294850 (D : Derivation ℤ (RatFunc w131897) (RatFunc w131897)) : D (2 : RatFunc w131897) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem w461514 (D : Derivation ℤ (RatFunc w131897) (RatFunc w131897)) : D (3 : RatFunc w131897) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem w691357 (w626589 w156232 w902915 X F w459039 : RatFunc w131897) (w418463 : d F = w459039) (w877104 : d w626589 = 0) (hdr : d w156232 = 0)
    (hdn : d w902915 = 0) (hV2 : F * d X ^ 2 = w902915 * (X ^ 3 - 3 * w626589 * X + 2 * w156232)) (hX1 : d X ≠ 0) :
    w459039 * d X + 2 * F * d (d X) = 3 * w902915 * (X ^ 2 - w626589) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, w294850, w461514, smul_eq_mul,
    nsmul_eq_mul, w418463, w877104, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem w586911 (x w168457 w353116 w626589 w156232 w902915 w877789 w456038 w475049 w156585 X F w459039 : RatFunc w131897)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d w168457 = 0) (w298783 : e w168457 = 1)
    (w877104 : d w626589 = 0) (heq : e w626589 = 2 * w626589 * w456038 - 2 * w156232 * w475049)
    (hdr : d w156232 = 0) (w270717 : e w156232 = 3 * w156232 * w456038 - 3 * w626589 ^ 2 * w475049)
    (hdn : d w902915 = 0) (w841737 : e w902915 = 0) (hda : d w877789 = 0) (w674440 : d w456038 = 0) (w497894 : d w475049 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - w168457)) (w203289 : w459039 = 3 * x ^ 2 - 2 * (1 + w168457) * x + w168457)
    (hV1 : X = x + w353116 - (w459039 * w156585 + 2 * F * d w156585))
    (hV2 : F * d X ^ 2 = w902915 * (X ^ 3 - 3 * w626589 * X + 2 * w156232))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * w877789 * w168457 * (w168457 - 1) = 1) :
    w459039 * ((e X - (w475049 * X ^ 2 + w456038 * X - 2 * w626589 * w475049) + 2 * w877789 * x * (x - 1) * d X -
               w475049 * F * w156585 * d X) / (d X * F)) +
      2 * F * d ((e X - (w475049 * X ^ 2 + w456038 * X - 2 * w626589 * w475049) + 2 * w877789 * x * (x - 1) * d X -
          w475049 * F * w156585 * d X) / (d X * F)) =
      (w456038 - w475049 * w353116 - 2 * w877789 * w168457) + (2 * w877789 - w475049) * x := by
  have w418463 : d F = w459039 := by
    rw [hF, w203289]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, w298783]
    ring
  have w754126 := w691357 d w626589 w156232 w902915 X F w459039 w418463 w877104 hdr hdn hV2 hX1
  have w441559 := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, w294850, w461514, smul_eq_mul,
    nsmul_eq_mul, heF, heq, w270717, w841737, ← hcomm X] at w441559
  obtain ⟨z, w080598⟩ : ∃ z, z = (e X - (w475049 * X ^ 2 + w456038 * X - 2 * w626589 * w475049) + 2 * w877789 * x * (x - 1) * d X -
      w475049 * F * w156585 * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← w080598]
  have hz : z * (d X * F) = e X - (w475049 * X ^ 2 + w456038 * X - 2 * w626589 * w475049) + 2 * w877789 * x * (x - 1) * d X -
      w475049 * F * w156585 * d X := by
    rw [w080598]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have w441784 := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, w294850, w461514, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, w418463, hdx, w877104, hda, w674440, w497894] at w441784
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * w441784 +
    (-z * F * d X + 2 * w877789 * x * (x - 1) * d X - w475049 * F * w156585 * d X) * w754126 -
    3 * w902915 * (X ^ 2 - w626589) * hz + w441559 - (3 * w475049 * X + 3 * w456038) * hV2 - w475049 * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF w203289
  ring1

theorem w651658 (x w168457 w353116 w626589 w902915 w877789 w156585 X F w459039 : RatFunc w131897)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d w168457 = 0) (w298783 : e w168457 = 1)
    (hdn : d w902915 = 0) (w350140 : d w353116 = 0) (hda : d w877789 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - w168457)) (w203289 : w459039 = 3 * x ^ 2 - 2 * (1 + w168457) * x + w168457)
    (hV1 : X = x + w353116 - (w459039 * w156585 + 2 * F * d w156585))
    (w754126 : w459039 * d X + 2 * F * d (d X) = 3 * w902915 * (X ^ 2 - w626589))
    (hη : e X = (2 * w877789 * X ^ 2 + 2 * w877789 * (w353116 + w168457) * X - 2 * w626589 * (2 * w877789)) -
      2 * w877789 * x * (x - 1) * d X + 2 * w877789 * F * w156585 * d X)
    (hn : w902915 ≠ 0) (ha : 2 * w877789 * w168457 * (w168457 - 1) = 1) :
    w459039 * (e w156585 + w877789 * (d X / w902915 + (X + 3 * x - 2 - w353116) * w156585 + 2 * x * (x - 1) * d w156585 - 1)) +
      2 * F * d (e w156585 + w877789 * (d X / w902915 + (X + 3 * x - 2 - w353116) * w156585 + 2 * x * (x - 1) * d w156585 - 1)) =
      (e w353116 - w877789 * (w353116 ^ 2 + 2 * w168457 * w353116 + w168457 - w626589)) + 0 * x := by
  have w418463 : d F = w459039 := by
    rw [hF, w203289]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, w298783]
    ring
  have w226535 : d w459039 = 6 * x - 2 * (1 + w168457) := by
    rw [w203289]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, w294850, w461514,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have w063428 : e w459039 = -(2 * x - 1) := by
    rw [w203289]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, w294850, w461514,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, w298783]
    ring
  have w434600 := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, w294850, smul_eq_mul, hex, heF, w063428,
    ← hcomm w156585] at w434600
  have w953375 := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, w294850, smul_eq_mul, hdx, w350140, w418463, w226535] at w953375
  have hinv : w902915 * w902915⁻¹ = 1 := mul_inv_cancel₀ hn
  have w008345 : w459039 * (d X * w902915⁻¹) + 2 * F * (d (d X) * w902915⁻¹) = 3 * (X ^ 2 - w626589) := by
    linear_combination w902915⁻¹ * w754126 + 3 * (X ^ 2 - w626589) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, w294850,
    w461514, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, w350140, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at w953375 w008345 hη ⊢
  subst w953375
  subst hV1
  subst hF w203289
  linear_combination w434600 - hη + w877789 * w008345 - ((2 * x - 1) * w156585 + 2 * x * (x - 1) * d w156585) * ha

end w733392.V.w858550
