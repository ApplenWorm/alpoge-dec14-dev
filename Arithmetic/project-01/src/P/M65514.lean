import P.M98263
import P.M45260
import P.M55892
import P.M07097
import P.M88122

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w270915

theorem w121564 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : A.F × A.F} (hp : E.w932892 p) :
    w225675 (E.v892529 p).w219048 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.w492462), w322504.w553964 (E.w915440 (e + 1)) -
        (2 * E.w492462 + 1) * ∑ v, (E.z v).v463997 - E.w492462 * (E.w492462 + 1) * A.M.v296260 - (∑ v, (E.z v).v463997) ^ 2 := by
  have a := w904492.v999155.w584842 E.tov999155 hp.1
  have b := w904492.v999155.w818702 E.tov999155 hp.1
  rw [w904492.v999155.w775319 E.tov999155 hp] at a b
  have hm : v296260 (A.M.Sub Unit) = 1 := A.v296260
  rw [w560912.w643623 hm, b]
  linarith

theorem w613835 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p p' : A.F × A.F} (hp : E.w932892 p) (hp' : E.w932892 p') :
    w225675 (E.v892529 p).w219048 = w225675 (E.v892529 p').w219048 := by
  rw [← Real.sqrt_sq (w603083 (E.v892529 p).w219048), ← Real.sqrt_sq (w603083 (E.v892529 p').w219048),
    w121564 A E hp, w121564 A E hp']

end w270915

open w270915 in
theorem w583339 (w105017 : w237942.w720238) (w422018 : w237942.w733280) : w306211 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w181890 : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]
  have hs0 : ∀ v, (0 : A.v129527) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have w338928 : C.E.w932892 (0, 1) := by simpa using w514021.w098432.v187697 C hs0
  have w194628 : A.w152852 (C.E.v892529 (0, 1)) := by simpa [v166225.w569116.v892529] using w514021.w098432.fin C hs0
  have w338032 : w904492.w327685 (C.E.v892529 (0, 1)) (k * R) := by simpa [v166225.w569116.v892529] using w514021.w098432.w155751 C hs0
  refine ⟨w237942.w574944 A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (w105017 A C.E w338928 s).trans ?_
    have hD := A.w285291 w194628
    have w463900 : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [w993491, C.w501155, w181890, C.w634693]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) w463900]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have w695145 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have w905690 : ∀ v, (((q : ℕ) ^ m : ℕ) : A.v129527) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have w178085 : C.E.w932892 ((u : A.F), 1) := by simpa [hu] using w514021.w098432.v187697 C w905690
  have e0 : C.v892529 0 = C.E.v892529 (0, 1) := by simp [v166225.w569116.v892529]
  have e1 : C.v892529 ((q : ℕ) ^ m) = C.E.v892529 ((u : A.F), 1) := by simp [v166225.w569116.v892529, hu]
  obtain ⟨z', w001209, w662402, -, w833574⟩ := A.w665973 w194628 (w904492.w327685.w694196 w338032) ((k : ℝ≥0)⁻¹)
  have w620119 : w904492.w327685 z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at w662402
  have G := w422018 A C.E q w338928 w695145.ne' w178085 w001209 w620119
  rw [hvu] at G
  push_cast at G
  have w130284 := w904492.w130284 A.v296260 C.E.tov999155 hk 1 (by simp) (by simpa using w338928) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) w620119
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at w130284
  have hm : v296260 (A.M.Sub Unit) = 1 := A.v296260
  have short := w560912.w473092 hm z' ((k : ℝ≥0)⁻¹ • C.E.v892529 (0, 1))
  rw [w560912.w500733] at short
  have w279962 : 0 ≤ w225675 (C.E.v892529 (0, 1)).w219048 := w603083 _
  have hQ : w225675 (C.E.v892529 (0, 1)).w219048 ^ 2 / k - 2 * w225675 (C.E.v892529 (0, 1)).w219048 ≤
      (C.E.h A.v296260).w625229 1 z' (R + 1) - z'.v463997 * ∑ v, (C.E.z v).v463997 := by
    nlinarith [w130284, mul_le_mul_of_nonneg_right (short.trans w833574) w279962]
  have hb : ((m : ℝ≥0) : ℝ) * ((w225675 (C.E.v892529 (0, 1)).w219048 / k) ^ 2 - 2 * (w225675 (C.E.v892529 (0, 1)).w219048 / k)) -
      2 * ((R : ℝ) + 1) * w237942.w574944 A C.E q / k ≤
      (A.v132842 q).b ((k : ℝ≥0)⁻¹ • C.E.v892529 ((u : A.F), 1)) ((A.v132842 q).v885041 ((m : ℝ≥0) • z')) := by
    have h := (A.v132842 q).w110835 (k : ℝ≥0)⁻¹ 0 (C.E.v892529 ((u : A.F), 1)) ((A.v132842 q).v885041 ((m : ℝ≥0) • z'))
    rw [w560912.w352774, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * w237942.w574944 A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have w966046 : w225675 ((k : ℝ≥0)⁻¹ • C.E.v892529 (0, 1)).w219048 = w225675 (C.E.v892529 (0, 1)).w219048 / k := by
    rw [w560912.w500733, w903466.w889675, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : w225675 ((k : ℝ≥0)⁻¹ • C.E.v892529 ((u : A.F), 1)).w219048 = w225675 (C.E.v892529 (0, 1)).w219048 / k := by
    rw [w560912.w500733, w903466.w889675, w613835 A C.E w178085 w338928, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : w225675 (C.E.v892529 (0, 1)).w219048 / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := w010284.w275908 hm (Nat.cast_nonneg _) (w438137.2 w338032)
    push_cast at h
    linarith
  have step := w439130.E.v902892.w727035.w415856.w281695 (A.v132842 q) _ _ z' (m : ℝ≥0) _ _ w966046 hX1 w833574 hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w660186 : (m : ℝ) ^ 2 * (8 * (w225675 (C.E.v892529 (0, 1)).w219048 / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * w237942.w574944 A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * w237942.w574944 A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (w225675 (C.E.v892529 (0, 1)).w219048 / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * w237942.w574944 A C.E q / k) =
        4 * m * (R + 1) * w237942.w574944 A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt w660186]

end w439130.w906888.v602443
