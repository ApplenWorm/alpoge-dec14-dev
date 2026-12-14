module
public import P.M92139

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem w373720 {x t : F} (hx : w903725 k x) (ht : w903725 k t) (P : v921748 k F)
    (h : F) : v711957 k t P h = v711957 k x P (h * w093574 k x t) := by
  unfold v711957
  rw [w534764 (w847504 P) hx t]
  congr 1
  ring

private theorem w078842 {x : F} (hx : w903725 k x) (P : v921748 k F) (h : F) :
    v711957 k x P h = v711957 k P.u P (h * w093574 k P.u x) :=
  w373720 (w847504 P) hx P h

private theorem w282660 (P : v921748 k F) {g : F} (hg : P.1 g ≤ 1) :
    v711957 k P.u P g = 0 :=
  w694222 (w847504 P) P (by
    rw [w853243 (w847504 P), mul_one]
    exact hg)

private theorem w640003 (P : v921748 k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    v711957 k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [w544606 (w847504 P), w092040]
  simp [hn]

private theorem w620044 (P : v921748 k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → v711957 k P.u P (w093574 k P.u f) = 0 := by
  have hsep := w847504 P
  have hu0 : P.u ≠ 0 := P.w622521.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact w282660 P (w182509 P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have w651705 : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [w651705, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.w350113 hf
        rw [← P.v456744 (mul_ne_zero h0 hu0), P.v232594 h0 hu0, P.w622521.2.1] at hlt
        exact (P.w866371 _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : w093574 k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, w853243 hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, w484795 hsep, ih g hreg, hd,
      w640003 P _ (by omega), add_zero]

private theorem w467857 (P : v921748 k F) (f : F) :
    v711957 k P.u P (w093574 k P.u f) = 0 := by
  refine w620044 P (-P.v121985 f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.w866371, P.v232594 hf (pow_ne_zero _ P.w622521.2.2), ← zpow_natCast, P.w674486,
      P.w622521.2.1]
    omega

theorem w428978 {x : F} (hx : w903725 k x) (P : v921748 k F) {f : F} (hf : f ≠ 0) :
    v711957 k x P (w093574 k x f / f) = (P.v121985 f : k) := by
  have hsep := w847504 P
  have hu0 : P.u ≠ 0 := P.w622521.2.2
  set m := P.v121985 f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.w719894 hw0, hw, P.v232594 hf (zpow_ne_zero _ hu0), P.w674486, P.w622521.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have w463900 : w093574 k P.u f / f =
      w093574 k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, w853243 hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [w078842 hx, ← mul_div_right_comm, mul_comm,
    ← w534764 hsep hx f, w463900, w484795 hsep, w544606 hsep, w092040,
    w282660 P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact w182509 P hwv.le

theorem w196754 {x : F} (hx : w903725 k x) (P : v921748 k F) (f : F) :
    v711957 k x P (w093574 k x f) = 0 := by
  rw [w078842 hx, mul_comm, ← w534764 (w847504 P) hx f]
  exact w467857 P f

end w655421
