import Mathlib
import P.M81519
import P.M91288
import P.M40213
import P.M62410
import P.M36797

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.V.w858550

open Polynomial

noncomputable section

theorem w890108 (h2b : w733392.V.w157720) (h5 : w733392.V.w248617) : w733392.V.w838468 := by
  intro w131897 _ _ _ l w308160 w239942 C _ δ hδ
  have w591485 : l - 1 ≠ 0 := sub_ne_zero.mpr w239942
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (w733392.v121985 l C : w131897) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have w750152 : w733392.Q l C ^ 3 - w733392.R l C ^ 2 ≠ 0 := by
    have h := h5 w131897 l w308160 w239942 C
    simpa [w733392.v601280, w733392.w987438, w733392.w891027, w733392.w219778] using h
  have w582426 : w733392.R l C ^ 2 - w733392.Q l C ^ 3 ≠ 0 := by
    intro h; apply w750152; linear_combination -h
  have w280678 : 2 * w733392.a l * l * (l - 1) = 1 := by
    rw [w733392.a]; field_simp
  set w456038 : w131897 := (2 * w733392.R l C * δ (w733392.R l C) - 3 * w733392.Q l C ^ 2 * δ (w733392.Q l C)) /
    (6 * (w733392.R l C ^ 2 - w733392.Q l C ^ 3)) with w169360
  set w475049 : w131897 := (2 * w733392.Q l C * δ (w733392.R l C) - 3 * w733392.R l C * δ (w733392.Q l C)) /
    (6 * (w733392.R l C ^ 2 - w733392.Q l C ^ 3)) with w249520
  have w699658 : δ (w733392.Q l C) = 2 * w733392.Q l C * w456038 - 2 * w733392.R l C * w475049 := by
    rw [w169360, w249520]; field_simp; ring
  have w942730 : δ (w733392.R l C) = 3 * w733392.R l C * w456038 - 3 * w733392.Q l C ^ 2 * w475049 := by
    rw [w169360, w249520]; field_simp; ring
  set ι := algebraMap w131897 (RatFunc w131897) with hι
  have w337739 : Function.Injective ι := (algebraMap w131897 (RatFunc w131897)).injective
  set x : RatFunc w131897 := RatFunc.X with w099048
  set F := algebraMap w131897[X] (RatFunc w131897) (w733392.f l) with w517647
  set w459039 := algebraMap w131897[X] (RatFunc w131897) (derivative (w733392.f l)) with w997347
  set X := w733392.V.w136728 l C with w836095
  set w156585 := w733392.w156585 l C with w287498
  set w902915 : RatFunc w131897 := ((w733392.v121985 l C : ℕ) : RatFunc w131897) with w109625
  have w455176 : w287158 x = 1 := w432342
  have w651762 : v426578 δ x = 0 := w630921 δ
  have hdc : ∀ c : w131897, w287158 (ι c) = 0 := w145917
  have w682459 : ∀ c : w131897, v426578 δ (ι c) = ι (δ c) := w625661 δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [w517647, w733392.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, w591455]
  have w203289 : w459039 = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [w997347, ← w427781, ← w517647, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, w455176, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [w733392.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : w131897)
  have hM : ∀ z, w733392.M l z = w459039 * z + 2 * F * w287158 z := by
    intro z; rw [w733392.M, w031183]
  have hV1 : X = x + ι (w733392.p l C) - (w459039 * w156585 + 2 * F * w287158 w156585) := by
    rw [← hM]; exact w733392.V.w806826 w131897 l C
  have hV2 : F * w287158 X ^ 2 = w902915 * (X ^ 3 - 3 * ι (w733392.Q l C) * X + 2 * ι (w733392.R l C)) := by
    have h := h2b w131897 l w308160 w239942 C
    rw [w733392.w965081 l C hn, w031183] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have w240097 : w902915 = ι (w733392.v121985 l C : w131897) := by rw [w109625, map_natCast]
  have w066495 : w902915 ≠ 0 := by
    rw [w240097]; exact (map_ne_zero ι).mpr hn
  have hdn : w287158 w902915 = 0 := by rw [w240097]; exact hdc _
  have w841737 : v426578 δ w902915 = 0 := by rw [w240097, w682459, Derivation.map_natCast, map_zero]
  have w298783 : v426578 δ (ι l) = 1 := by rw [w682459, hδ, map_one]
  have ha : 2 * ι (w733392.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι w280678
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : w287158 X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := w716400 X h0
    have w138088 : w733392.M l w156585 = ι (w733392.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (w733392.V.w892847 w131897 l w308160 w239942 w156585 _ _ w138088).2.2
    exact one_ne_zero this
  have heq' : v426578 δ (ι (w733392.Q l C)) = 2 * ι (w733392.Q l C) * ι w456038 - 2 * ι (w733392.R l C) * ι w475049 := by
    rw [w682459, w699658]; simp only [map_sub, map_mul, map_ofNat]
  have w749172 : v426578 δ (ι (w733392.R l C)) = 3 * ι (w733392.R l C) * ι w456038 - 3 * ι (w733392.Q l C) ^ 2 * ι w475049 := by
    rw [w682459, w942730]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := w586911 w287158 (v426578 δ) x (ι l) (ι (w733392.p l C)) (ι (w733392.Q l C)) (ι (w733392.R l C)) w902915
    (ι (w733392.a l)) (ι w456038) (ι w475049) w156585 X F w459039 w432342 (w630921 δ) (hdc _) w298783 (hdc _)
    heq' (hdc _) w749172 hdn w841737 (hdc _) (hdc _) (hdc _)
    (v473848 δ) hF w203289 hV1 hV2 hX1 hF0 ha
  obtain ⟨z, w080598⟩ : ∃ z, z = (v426578 δ X - (ι w475049 * X ^ 2 + ι w456038 * X - 2 * ι (w733392.Q l C) * ι w475049) +
      2 * ι (w733392.a l) * x * (x - 1) * w287158 X - ι w475049 * F * w156585 * w287158 X) / (w287158 X * F) := ⟨_, rfl⟩
  rw [← w080598] at hs1
  have w229801 : w733392.M l z = ι (w456038 - w475049 * w733392.p l C - 2 * w733392.a l * l) + ι (2 * w733392.a l - w475049) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨w333658, hα, hβ⟩ := w733392.V.w892847 w131897 l w308160 w239942 z _ _ w229801
  have w053627 : w475049 = 2 * w733392.a l := by linear_combination -hβ
  have w578897 : w456038 = 2 * w733392.a l * (w733392.p l C + l) := by linear_combination hα + w733392.p l C * w053627
  have hη : v426578 δ X = (2 * ι (w733392.a l) * X ^ 2 + 2 * ι (w733392.a l) * (ι (w733392.p l C) + ι l) * X -
      2 * ι (w733392.Q l C) * (2 * ι (w733392.a l))) - 2 * ι (w733392.a l) * x * (x - 1) * w287158 X +
      2 * ι (w733392.a l) * F * w156585 * w287158 X := by
    have w396551 : ι w475049 = 2 * ι (w733392.a l) := by rw [w053627, map_mul, map_ofNat]
    have w215903 : ι w456038 = 2 * ι (w733392.a l) * (ι (w733392.p l C) + ι l) := by
      rw [w578897, map_mul, map_mul, map_add, map_ofNat]
    rw [w333658, eq_comm, div_eq_zero_iff] at w080598
    rcases w080598 with h | h
    · rw [w215903, w396551] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have w754126 := w691357 w287158 (ι (w733392.Q l C)) (ι (w733392.R l C)) w902915 X F w459039
    (by rw [w517647, w997347, w427781]) (hdc _) (hdc _) hdn hV2 hX1
  have w344415 := w651658 w287158 (v426578 δ) x (ι l) (ι (w733392.p l C)) (ι (w733392.Q l C)) w902915 (ι (w733392.a l)) w156585 X F w459039
    w432342 (w630921 δ) (hdc _) w298783 hdn (hdc _) (hdc _) (v473848 δ) hF w203289 hV1 w754126 hη w066495 ha
  have w869803 := w344415
  rw [← hM, w682459] at w869803
  have w914762 : w733392.M l (v426578 δ w156585 + ι (w733392.a l) * (w287158 X / w902915 + (X + 3 * x - 2 - ι (w733392.p l C)) * w156585 +
      2 * x * (x - 1) * w287158 w156585 - 1)) =
      ι (δ (w733392.p l C) - w733392.a l * (w733392.p l C ^ 2 + 2 * l * w733392.p l C + l - w733392.Q l C)) + ι 0 * x := by
    rw [w869803]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (w733392.V.w892847 w131897 l w308160 w239942 _ _ _ w914762).2.1
  have w697374 : δ (w733392.p l C) = w733392.a l * (w733392.p l C ^ 2 + 2 * l * w733392.p l C + l - w733392.Q l C) := by
    linear_combination hp
  have w865852 : δ (w733392.a l) = -(2 * w733392.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ w280678
    have hδ2 : δ (2 : w131897) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (w733392.a l) * h - δ (w733392.a l) * w280678
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (w733392.w219778 l C) (w733392.D ℤ (w733392.w545725 ℤ))
    rw [w733392.w394524, map_one, hδ]
  · show δ (w733392.a l) = MvPolynomial.aeval (w733392.w219778 l C) (w733392.D ℤ (w733392.w192082 ℤ))
    rw [w733392.w730555]
    simp [w733392.w192082, w733392.w545725, w733392.w219778, w865852]
  · show δ (w733392.P l C) = MvPolynomial.aeval (w733392.w219778 l C) (w733392.D ℤ (w733392.w689860 ℤ))
    rw [w733392.w598958]
    simp [w733392.w192082, w733392.w545725, w733392.w689860, w733392.w987438, w733392.w234395, w733392.w219778, w733392.P, w697374, hδ]
    linear_combination -w280678
  · show δ (w733392.Q l C) = MvPolynomial.aeval (w733392.w219778 l C) (w733392.D ℤ (w733392.w987438 ℤ))
    rw [w733392.w496795]
    simp [w733392.w192082, w733392.w689860, w733392.w987438, w733392.w891027, w733392.w219778, w733392.P, w699658, w578897, w053627]
    ring
  · show δ (w733392.R l C) = MvPolynomial.aeval (w733392.w219778 l C) (w733392.D ℤ (w733392.w891027 ℤ))
    rw [w733392.w902677]
    simp [w733392.w192082, w733392.w689860, w733392.w987438, w733392.w891027, w733392.w219778, w733392.P, w942730, w578897, w053627]
    ring

end

end w733392.V.w858550
