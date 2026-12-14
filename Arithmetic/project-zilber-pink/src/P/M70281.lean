import P.M04220
import P.M32153

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492 w439130.w906888.v602443

namespace w360063
variable {A : v166225}

private theorem w236813 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k} (h : E.w540751 π E')
    (s q : A.v129527) (e : ℕ) :
    w919496.rel ((E'.w915440 e).map (w781849 (π.v163401 s, π.v163401 q) e) : (A.v163401 π).M.Sub Unit)
      (A.v040221 π ((E.w915440 e).map (w781849 ((s : A.F), (q : A.F)) e))) ≤ w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) := by
  have low := A.B.w026524 π (w781849 (s, q) e) (E.w915440 e)
  rw [w904492.w805920, v341367, w904492.w805920] at low
  refine (w919496.w895721 _ low).trans ?_
  rw [← w322504.w377411, ← A.B.w884336 π (E.w915440 e),
    ← w322504.w462199 (w514021.w273078.w864523 E h e)]
  exact ENNReal.toReal_mono (w322504.w306537 _ _) (w924590.w112482 _ _ _ _)


private theorem w773459 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k} (h : E.w540751 π E')
    {s q : A.v129527} (hs : E'.w932892 (π.v163401 s, π.v163401 q)) : E.w932892 ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.w858857 v 0 0 : A.v129527) * s + (E.w858857 v 0 1 : A.v129527) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [w904492.v999155.v957874, E.cast v, w837720] using h₀
  simpa [w904492.v999155.v957874, h.1 v, w837720] using congrArg π.v163401 int

private theorem w314736 {k : ℕ} (E : A.B.w494126 k) (π : A.w682678) (E' : w904492.v999155 (A.v163401 π).M k) (s q : A.v129527)
    (h : E.w540751 π E') (hs' : E'.w932892 (π.v163401 s, π.v163401 q)) :
    dist (A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))) (E'.v892529 (π.v163401 s, π.v163401 q)) ^ 2 ≤
      4 * E.w492462 * ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (E'.w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1))) := by
  have hp := w773459 E h hs'
  have w181890 : E'.w492462 = E.w492462 := by rw [w904492.v999155.w492462, h.2.2, w904492.v999155.w492462]
  have hx : w510657 (E'.v892529 (π.v163401 s, π.v163401 q)) 1 E.w492462 :=
    w438137.2 (w181890 ▸ E'.w775319 hs' ▸ E'.w093978 hs'.1)
  have hy : w510657 (A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))) 1 E.w492462 :=
    w438137.2 (v166225.w267651 π (E.w775319 hp ▸ E.w093978 hp.1))
  have mean : (E'.v892529 (π.v163401 s, π.v163401 q)).v463997 = (A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))).v463997 := by
    rw [v166225.w194888, ← E.w775319 hp, ← E'.w775319 hs', E.w818702 hp.1, E'.w818702 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact v166225.w194888 π (E.z v)
  have l1 : ∫ a, w919496.rel ((E'.v892529 (π.v163401 s, π.v163401 q)).step a)
      ((A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (E'.w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1))) := by
    rw [w095602 one_pos (r := E.w492462) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => w919496.w644840 (by rw [hy.w694196.low a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => w919496.w644840 (by rw [hx.2.2 a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [w982506.w988747 _ fun a => w919496.rel ((E'.v892529 (π.v163401 s, π.v163401 q)).step a)
      ((A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [v166225.w345391, w982506.w423134 E.tov999155 hp, ← w181890, w982506.w423134 E' hs']
    exact w236813 E h s q _
  have law := (w560912.w542077 hx.w694196 hy.w694196).1
  rw [w560912.w349975 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.w492462.cast_nonneg (α := ℝ))]

private theorem w407761 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.w932892 p) : D.w932892 (c • p) ∧ D.v892529 (c • p) = D.v892529 p := by
  have off : D.w932892 (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [w904492.v999155.v957874, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.w775319 off, ← D.w775319 hp]
  exact w560912.ext (funext fun a => (D.w629235 (D.v498322 a)).w407761 p hc)

end w360063
open w360063

theorem w674198 : w360063 := by
  intro A k R H N z C
  have rr : (C.E.w492462 : ℝ) = k * R := by exact_mod_cast w826909.w845736 C
  refine ⟨w826909.w481695 C.E, w826909.w369712 C.E,
    ⟨w826909.w627281 w514021.w218690 C.E, w826909.w450446 w514021.w218690 C.E⟩,
    ⟨w826909.w548660 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (w826909.w024210 w514021.w768958 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.w501155
    simp only [hz, C.w634693, rr, w993491]
    have w595371 : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := w514021.w925628 A C P hP
  have hE := hex.choose_spec
  have w866590 : P.v163401 (Q : A.v129527) = (Q : w637941 P.1) := by simp [Pair.v163401]
  have hc : (Q : w637941 P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have w833175 : P.v163401 s = (Q : w637941 P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have w671084 : (Q : w637941 P.1) ^ ((P.1 : ℕ) - 2) * (Q : w637941 P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (w637941 P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (w637941 P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.v129527 := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.v129527) * s with w849109
  have w202607 : P.v163401 s' = σ.coeff 0 := by
    rw [w849109, map_mul, map_natCast, w833175, Nat.cast_pow, ← mul_assoc, w671084, one_mul]
  have w916795 : hex.choose.w932892 (P.v163401 s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [w904492.v999155.v957874, hE.1 v, C.w858857 v, w353126.v272779, w202607, sub_eq_add_neg] using hu
  have w167635 : (P.v163401 s, P.v163401 (Q : A.v129527)) = (Q : w637941 P.1) • (P.v163401 s', (1 : w637941 P.1)) := by
    rw [w202607, w833175, w866590]
    simp [Prod.smul_mk]
  obtain ⟨w297010, w185030⟩ := w407761 hex.choose (P.v163401 s', 1) hc w916795
  rw [← w167635] at w297010 w185030
  have d := w314736 C.E P hex.choose s (Q : A.v129527) hE w297010
  have hres : w356867 σ = w356867 (P.2 s') := by
    simp only [w356867]
    rw [← w202607]
    rfl
  have w822533 := w514021.w520436 A C P hex.choose s' hE inj w916795
  rw [hres, w822533, ← w185030, w826909.w091630 C.E hex, ← rr]
  simpa [w029595] using d

end w439130.w906888.w682013.v992012
