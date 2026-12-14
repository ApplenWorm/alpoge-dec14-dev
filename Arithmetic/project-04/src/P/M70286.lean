import Mathlib
import P.M68118
import P.M98554
import P.M90283
import P.M72940
import P.M49429
import P.M70814

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w537151

open w733392.w556726

def w840132 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (w651222 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖w972207 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

lemma w783438 {l : ℂ} (Λ : v885827 l) : Λ.M.det ≠ 0 := by
  intro hd
  rw [Matrix.det_fin_two] at hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ)) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.w646646, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₁ * this
  have e2 : ((-(Λ.M 1 0 : ℝ)) : ℂ) * Λ.L1.ω₁ + ((Λ.M 0 0 : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.w646646, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₂ * this
  have w674330 := LinearIndependent.pair_iff.mp Λ.L1.indep (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ))
    (by simpa [Complex.real_smul] using e1)
  have w399631 := LinearIndependent.pair_iff.mp Λ.L1.indep (-(Λ.M 1 0 : ℝ)) (Λ.M 0 0 : ℝ)
    (by simpa [Complex.real_smul] using e2)
  have w783849 : Λ.M 0 0 = 0 := by exact_mod_cast w399631.2
  have w254759 : Λ.M 0 1 = 0 := by have := w674330.2; simp at this; exact_mod_cast this
  have hω := w026040 Λ.L1
  apply hω
  rw [Λ.w646646, w783849, w254759]
  simp

lemma w161285 {l : ℂ} (Λ : v885827 l) : 0 < Λ.N := Int.natAbs_pos.mpr (w783438 Λ)

lemma w732320 {l : ℂ} (Λ : v885827 l) : (Λ.N : ℝ) = |(Λ.M.det : ℝ)| := by
  rw [v885827.N, Nat.cast_natAbs, Int.cast_abs]

lemma w342632 {l : ℂ} (Λ : v885827 l) : ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖ := by
  have hmem : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ∈ Λ.L1.lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨Λ.M 1 1, -Λ.M 0 1, ?_⟩
    rw [Λ.w646646, Λ.hM1, Matrix.det_fin_two]
    push_cast
    ring
  have w713276 : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast w783438 Λ) (w026040 Λ.L2)
  have := (w300230 Λ.L1 Λ.w950841).2 _ hmem w713276
  rw [norm_mul, Complex.norm_intCast, ← w732320] at this
  exact this

lemma w208557 (L : PeriodPair) (k : ℕ) (hk : 2 ≤ k) : L.ω₁ / k ∉ L.lattice := by
  intro h
  have h' : ((1 / k : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
    convert h using 1; push_cast; ring
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
  have hk' : ((1 / k : ℚ)).den = k := by
    rw [one_div, Rat.inv_natCast_den]; simp; omega
  omega

end w733392.w556726.w537151

namespace w733392.w556726.w537151

open w733392.w556726

lemma w739438 (w315701 : U.w851666) {l : ℂ} (Λ : v885827 l) (z : ℂ) (hz : z ∉ Λ.L1.lattice) :
    (w651222 l).toAffine.Nonsingular (U.w229205 Λ.L1 (v150566 l) z) (U.w904413 Λ.L1 z) := by
  have w713276 : U.w582343 Λ.L1 (v150566 l) (U.w745393 Λ.L1 (v150566 l)) z ≠ 0 :=
    fun h => hz (((w315701 Λ.L1 (v150566 l)).2.1 z).mp h)
  rw [← U.w777413 Λ.L1 l Λ.w924319]
  unfold U.w582343 at w713276
  split_ifs at w713276 with h
  · exact h.2
  · exact absurd rfl w713276

lemma w711489 (w315701 : U.w851666) (w170737 : U.w036511) {l : ℂ} (Λ : v885827 l) : l ≠ 0 ∧ l ≠ 1 := by
  constructor
  · intro hl
    obtain ⟨z, hz, w525928⟩ := w170737 Λ.L1 (v150566 l / 3)
    have h := w739438 w315701 Λ z hz
    have hx : U.w229205 Λ.L1 (v150566 l) z = 0 := by simp [U.w229205, w525928]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [w651222, v150566] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.w904413 Λ.L1 z ^ 2 = 0 := by linear_combination he
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro hl
    obtain ⟨z, hz, w525928⟩ := w170737 Λ.L1 (v150566 l / 3 + 1)
    have h := w739438 w315701 Λ z hz
    have hx : U.w229205 Λ.L1 (v150566 l) z = 1 := by simp [U.w229205, w525928]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [w651222, v150566] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.w904413 Λ.L1 z ^ 2 = 0 := by linear_combination he
    have hy0 := pow_eq_zero_iff two_ne_zero |>.mp this
    rcases hy with hy | hy
    · norm_num at hy
    · exact hy hy0

end w733392.w556726.w537151

namespace w733392.w556726.w537151

open w733392.w556726

lemma w868340 (L : PeriodPair) (hL : v354052 L) :
    ∀ w ∈ L.lattice, ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
  intro w hw
  by_cases h0 : w = 0
  · simp [h0]
  · have hs := (w300230 L hL).2 w hw h0
    have h1 : ‖w‖ - ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le w _
    have h2 : ‖L.ω₁ / 10‖ = ‖L.ω₁‖ / 10 := by simp
    rw [h2] at h1 ⊢
    linarith [norm_nonneg L.ω₁]

lemma w074036 (w234689 : w840132) (w315701 : U.w851666) (w170737 : U.w036511) {l : ℂ} (Λ : v885827 l) :
    ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ := by
  obtain ⟨w308160, w239942⟩ := w711489 w315701 w170737 Λ
  set L := Λ.L1 with w842274
  set z : ℂ := L.ω₁ / ((10 : ℕ) : ℂ) with hz
  have w811480 : z ∉ L.lattice := w208557 L 10 (by norm_num)
  set P := U.w582343 L (v150566 l) (U.w745393 L (v150566 l)) z with hP
  have w441061 := (w315701 L (v150566 l)).2.1
  have hP0 : P ≠ 0 := fun h => w811480 ((w441061 z).mp h)
  have w754179 : (10 : ℕ) • P = 0 := by
    let φ : ℂ →+ (U.w745393 L (v150566 l)).toAffine.Point :=
      AddMonoidHom.mk' (U.w582343 L (v150566 l) (U.w745393 L (v150566 l))) (w315701 L (v150566 l)).1
    have e : (10 : ℕ) • P = φ ((10 : ℕ) • z) := by rw [map_nsmul]; rfl
    rw [e]
    have w337609 : (10 : ℕ) • z = L.ω₁ := by
      rw [nsmul_eq_mul, hz]; field_simp
    rw [w337609]
    exact (w441061 L.ω₁).mpr L.ω₁_mem_lattice
  have hxP : w972207 P = U.w229205 L (v150566 l) z := by
    have w418994 := hP0
    simp only [hP, U.w582343] at w418994 ⊢
    split_ifs at w418994 ⊢ with h
    · rfl
    · exact absurd rfl w418994
  have w932776 : ∀ (T : (U.w745393 L (v150566 l)).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖w972207 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ := by
    rw [U.w777413 L l Λ.w924319]; exact w234689 l w308160 w239942
  have hx := w932776 P 10 (by norm_num) w754179 hP0
  rw [hxP] at hx
  have w563695 : z = L.ω₁ / 10 := by rw [hz]; norm_num
  have hA := (w662520 L Λ.w950841 z (by rw [w563695]; exact div_ne_zero (w026040 L) (by norm_num))
    (by rw [w563695]; exact w868340 L Λ.w950841)).2.2
  have ha : ‖z / L.ω₁‖ = 1 / 10 := by
    have e : L.ω₁ / 10 / L.ω₁ = 1 / 10 := by field_simp [w026040 L]
    rw [w563695, e]; norm_num
  rw [ha] at hA
  have hmax : max (1 / 10 : ℝ) ((1 / 10) ^ 2) = 1 / 10 := by norm_num
  rw [hmax] at hA
  have w038838 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (w026040 L)
  set q := ‖L.ω₁‖⁻¹ ^ 2 with hq
  have hinv : ‖1 / z ^ 2‖ = 100 * q := by
    rw [w563695, hq, norm_div, norm_one, norm_pow, norm_div]
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  have hwp : PeriodPair.weierstrassP L z = U.w229205 L (v150566 l) z + v150566 l / 3 := by
    simp [U.w229205]
  have w158765 : ‖v150566 l / 3‖ ≤ (1 + ‖l‖) / 3 := by
    rw [norm_div, Complex.norm_ofNat, v150566, norm_neg]
    gcongr
    exact (norm_add_le _ _).trans (by simp)
  have w881442 : ‖1 / z ^ 2‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖PeriodPair.weierstrassP L z‖ := by
    have := norm_sub_le (PeriodPair.weierstrassP L z) (PeriodPair.weierstrassP L z - 1 / z ^ 2)
    rw [sub_sub_cancel] at this
    linarith
  have w635930 : ‖PeriodPair.weierstrassP L z‖ ≤ ‖U.w229205 L (v150566 l) z‖ + ‖v150566 l / 3‖ := by
    rw [hwp]; exact norm_add_le _ _
  have hm1 : 1 ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  rw [hinv] at w881442
  have w190203 : 0 ≤ q := by positivity
  norm_num at hx
  nlinarith

end w733392.w556726.w537151

namespace w733392.w556726

open w733392.w556726.w537151

theorem w537151.w081535 (w234689 : w840132) (w315701 : U.w851666) (w170737 : U.w036511) : w733392.w556726.A.w061739 := fun _ Λ =>
  ⟨w074036 w234689 w315701 w170737 Λ, w342632 Λ⟩

end w733392.w556726

namespace w733392.w556726.w537151

open w733392.w556726 NumberField

lemma w173581 (t : ℝ) : max 1 t ≤ Real.exp t.posLog := by
  rcases le_or_gt t 1 with h | h
  · rw [max_eq_left h]; exact Real.one_le_exp Real.posLog_nonneg
  · rw [max_eq_right h.le]
    have h1 : Real.log t ≤ t.posLog := by simp [Real.posLog_def]
    calc t = Real.exp (Real.log t) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp t.posLog := Real.exp_le_exp.mpr h1

lemma w073201 {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (x : K) :
    max 1 ‖ι x‖ ≤ Real.exp (Height.logHeight₁ x) := by
  refine (w173581 _).trans (Real.exp_le_exp.mpr ?_)
  rw [NumberField.logHeight₁_eq]
  set v := InfinitePlace.mk ι
  have w573381 : v x = ‖ι x‖ := InfinitePlace.apply ι x
  have h1 : (v.mult : ℝ) * (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    Finset.single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w x).posLog)
      (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ᶠ w : FinitePlace K, (w x).posLog := finsum_nonneg fun _ => Real.posLog_nonneg
  have h3 : (v x).posLog ≤ (v.mult : ℝ) * (v x).posLog :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  rw [← w573381]
  linarith

lemma w710222 (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ Real.exp (2 * t)) : a ≤ Real.exp t := by
  have e : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e] at h
  exact (pow_le_pow_iff_left₀ ha (Real.exp_pos t).le two_ne_zero).mp h

end w733392.w556726.w537151

namespace w733392.w556726

open w733392.w556726.w537151

theorem w537151.w549476 (w234689 : w840132) (w315701 : U.w851666) (w170737 : U.w036511) : w733392.w556726.A.w400043 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  obtain ⟨hl, _, _, hd, w006114⟩ := H
  have w372449 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have w110546 : (1 : ℝ) ≤ Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := w733392.G.w373690 K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast w161285 Λ
  have w137266 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have w767044 : v750528 l1 Λ.N = 3 * v818239 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast w006114
  have hm : max 1 ‖l‖ ≤ Real.exp (ℓ / 3000) := by
    rw [← hl]
    refine (w073201 ι l1).trans (Real.exp_le_exp.mpr ?_)
    rw [hb]
    have hg0 : 0 ≤ v818239 l1 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have w729679 : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    have w911673 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by
      have hg0 : 0 ≤ v818239 l1 := by
        by_contra hc; push Not at hc; nlinarith
      nlinarith
    calc (Λ.N : ℝ) ≤ 6 * Λ.N := by linarith
      _ = Real.exp (Real.log (6 * (Λ.N : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (ℓ / 26000) := Real.exp_le_exp.mpr w911673
  have hA := w074036 w234689 w315701 w170737 Λ
  have w038838 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (w026040 Λ.L1)
  have w233337 : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (w026040 Λ.L2)
  have h21 : (21 : ℝ) ≤ Real.exp (ℓ / 100) := by
    have := Real.add_one_le_exp (ℓ / 100); linarith
  have w094685 : ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 100) * Real.exp (ℓ / 3000) :=
    hA.trans (mul_le_mul h21 hm (by positivity) (by positivity))
  have hN := w342632 Λ
  have hinv : ‖Λ.L2.ω₁‖⁻¹ ≤ Λ.N * ‖Λ.L1.ω₁‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ w233337, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ w038838]
    linarith
  refine ⟨w710222 _ _ (by positivity) ?_, w710222 _ _ (by positivity) ?_⟩
  · refine w094685.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · have hs : ‖Λ.L2.ω₁‖⁻¹ ^ 2 ≤ (Λ.N : ℝ) ^ 2 * ‖Λ.L1.ω₁‖⁻¹ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
    have hN2 : (Λ.N : ℝ) ^ 2 ≤ Real.exp (ℓ / 26000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) w729679 2
    refine hs.trans ((mul_le_mul hN2 w094685 (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

end w733392.w556726

namespace w733392.w556726.w537151

open w733392.w556726 NumberField

lemma w367370 (L : PeriodPair) (z : ℂ) :
    ∃ w579066 ∈ L.lattice, ∀ w ∈ L.lattice, ‖z - w579066‖ ≤ ‖z - w‖ := by
  obtain ⟨y, hy, hd⟩ := L.isClosed_lattice.exists_infDist_eq_dist
    ⟨0, L.lattice.zero_mem⟩ z
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
  exact Metric.infDist_le_dist_of_mem hw

lemma w208317 (L : PeriodPair) (hL : v354052 L) (z : ℂ)
    (hR : ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖z - w‖) :
    ‖PeriodPair.weierstrassP L z‖ ≤ (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 := by
  obtain ⟨w579066, hw0, w159613⟩ := w367370 L z
  have w038838 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (w026040 L)
  set z' := z - w579066
  have hper : PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L z' :=
    (L.weierstrassP_sub_coe z ⟨w579066, hw0⟩).symm
  have w116925 : ‖L.ω₁‖ ≤ ‖z'‖ := hR w579066 hw0
  have hz' : z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le w038838 w116925)
  have w005232 : ∀ w ∈ L.lattice, ‖z'‖ ≤ ‖z' - w‖ := by
    intro w hw
    have := w159613 (w579066 + w) (L.lattice.add_mem hw0 hw)
    rw [show z - (w579066 + w) = z' - w by simp [z']; ring] at this
    exact this
  obtain ⟨_, ha, hwp⟩ := w662520 L hL z' hz' w005232
  have hT : 1 ≤ ‖L.ω₂ / L.ω₁‖ := hL.2.2
  set a := ‖z' / L.ω₁‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hmax : max a (a ^ 2) ≤ ‖L.ω₂ / L.ω₁‖ ^ 2 := by
    apply max_le
    · nlinarith
    · exact pow_le_pow_left₀ ha0 ha 2
  have hinv : ‖1 / z' ^ 2‖ ≤ ‖L.ω₁‖⁻¹ ^ 2 := by
    rw [norm_div, norm_one, norm_pow, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ w038838 w116925) 2
  have hq : 0 ≤ ‖L.ω₁‖⁻¹ ^ 2 := by positivity
  have w881442 : ‖PeriodPair.weierstrassP L z'‖ ≤
      ‖PeriodPair.weierstrassP L z' - 1 / z' ^ 2‖ + ‖1 / z' ^ 2‖ := by
    have := norm_add_le (PeriodPair.weierstrassP L z' - 1 / z' ^ 2) (1 / z' ^ 2)
    rwa [sub_add_cancel] at this
  rw [hper]
  have w594358 : 252 * max a (a ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 ≤
      252 * ‖L.ω₂ / L.ω₁‖ ^ 2 * ‖L.ω₁‖⁻¹ ^ 2 := by gcongr
  nlinarith

lemma w035384 (n : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - n| := by
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith

lemma w232074 (L : PeriodPair) (t : ℂ)
    (ht : |t.im| ≤ (L.ω₂ / L.ω₁).im / 4) (hy : 0 ≤ (L.ω₂ / L.ω₁).im) :
    ∀ w ∈ L.lattice, ‖L.ω₁‖ * ((L.ω₂ / L.ω₁).im / 4) ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ := by
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hω := w026040 L
  set τ := L.ω₂ / L.ω₁
  have e : L.ω₂ / 2 + t * L.ω₁ - (m * L.ω₁ + n * L.ω₂) =
      L.ω₁ * (t - m + (1 / 2 - n) * τ) := by
    simp only [τ]; field_simp; ring
  rw [e, norm_mul]
  gcongr
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have w588651 : (t - m + (1 / 2 - n) * τ).im = t.im + ((1 / 2 : ℝ) - n) * τ.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [w588651]
  have h1 := w035384 n
  have h2 : (1 / 2 : ℝ) * τ.im ≤ |((1 / 2 : ℝ) - n) * τ.im| := by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul_of_nonneg_right h1 hy
  have h3 := abs_sub_abs_le_abs_sub (((1 / 2 : ℝ) - n) * τ.im) (-t.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at h3
  linarith

end w733392.w556726.w537151

namespace w733392.w556726.w537151

open w733392.w556726 NumberField

lemma w301682 (L : PeriodPair) (hL : v354052 L) (hy : 4 ≤ (L.ω₂ / L.ω₁).im) :
    ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)‖ *
      Real.sinh (Real.pi * ((L.ω₂ / L.ω₁).im / 4)) ≤
      12 * (2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := by
  set y := (L.ω₂ / L.ω₁).im
  set M := 2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)
  set φ : ℂ → ℂ := fun t =>
    PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)
  have w038838 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (w026040 L)
  have hy0 : 0 ≤ y := by linarith
  have w965006 : ∀ t : ℂ, |t.im| ≤ y / 4 → ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ :=
    fun t ht w hw => le_trans (by nlinarith) (w232074 L t ht hy0 w hw)
  have hnot : ∀ t : ℂ, |t.im| ≤ y / 4 → L.ω₂ / 2 + t * L.ω₁ ∉ L.lattice := by
    intro t ht hmem
    have := w965006 t ht _ hmem
    rw [sub_self, norm_zero] at this
    linarith
  have w700477 : ∀ t : ℂ, |t.im| ≤ y / 4 →
      ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁)‖ ≤
        (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 :=
    fun t ht => w208317 L hL _ (w965006 t ht)
  have h0 : |(0 : ℂ).im| ≤ y / 4 := by simp; linarith
  have hdiff : DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ y / 4} := by
    intro t ht
    have hz := hnot t ht
    have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) (L.ω₂ / 2 + t * L.ω₁) :=
      (L.differentiableOn_weierstrassP _ hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have hc : DifferentiableAt ℂ (fun t : ℂ => L.ω₂ / 2 + t * L.ω₁) t := by fun_prop
    exact ((hd.comp t hc).sub (differentiableAt_const _)).differentiableWithinAt
  have hper : ∀ t : ℂ, |t.im| ≤ y / 4 → φ (t + 1) = φ t := by
    intro t _
    simp only [φ]
    have := L.weierstrassP_add_coe (L.ω₂ / 2 + t * L.ω₁) ⟨L.ω₁, L.ω₁_mem_lattice⟩
    rw [show L.ω₂ / 2 + (t + 1) * L.ω₁ = L.ω₂ / 2 + t * L.ω₁ + L.ω₁ by ring]
    rw [this]
  have hM : ∀ t : ℂ, |t.im| ≤ y / 4 → ‖φ t‖ ≤ M := by
    intro t ht
    simp only [φ, M]
    have h1 := w700477 t ht
    have h2 := w700477 0 h0
    rw [zero_mul, add_zero] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have w494155 : ∀ j : ℕ, j < 1 → ‖φ ((j : ℂ) / ((1 : ℕ) : ℂ))‖ ≤ 0 := by
    intro j hj
    have : j = 0 := by omega
    subst this
    simp [φ]
  have w137697 := w733392.w556726.w592416 φ (y / 4) M 0 1 odd_one (by norm_num; linarith) le_rfl
    (by simpa using hdiff) (by simpa using hper) (by simpa using hM) w494155 (1 / 2)
    (by simp)
  have hs : 0 < Real.sinh (Real.pi * (y / 4)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, add_zero, zero_add] at w137697
  rw [le_div_iff₀ hs] at w137697
  exact w137697

lemma w928661 (L : PeriodPair) (c h : ℂ) (h2 : 2 * h ∈ L.lattice) (hh : h ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L h = 0 ∧
      Polynomial.eval (PeriodPair.weierstrassP L h - c / 3) (w069397 L c) = 0 := by
  have hd : PeriodPair.derivWeierstrassP L h = 0 := by
    have e1 := L.derivWeierstrassP_neg h
    have e2 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
    rw [show h - 2 * h = -h by ring] at e2
    rw [e2] at e1
    linear_combination e1 / 2
  refine ⟨hd, ?_⟩
  have hsq := L.derivWeierstrassP_sq h hh
  rw [hd] at hsq
  simp only [w069397, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * hsq

lemma w457806 (ρ : Fin 3 → ℂ) (x : ℂ)
    (h : Polynomial.eval x (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) = 0) :
    ∃ i, x = ρ i := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi⟩

lemma w408646 (L : PeriodPair) (c : ℂ) (w141456 : U.w679041) (ρ : Fin 3 → ℂ)
    (w117693 : w069397 L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) :
    ∃ i j, PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) -
      PeriodPair.weierstrassP L (L.ω₂ / 2) = ρ j - ρ i ∧ ρ j ≠ ρ i := by
  have hn2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hn3 : L.ω₂ / 2 + 1 / 2 * L.ω₁ ∉ L.lattice := by
    intro h
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert h using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this
  have w304552 : 2 * (L.ω₂ / 2) ∈ L.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have w078760 : 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) ∈ L.lattice := by
    rw [show 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) = L.ω₁ + L.ω₂ by ring]
    exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  obtain ⟨d2, r2⟩ := w928661 L c _ w304552 hn2
  obtain ⟨d3, w080042⟩ := w928661 L c _ w078760 hn3
  rw [w117693] at r2 w080042
  obtain ⟨i, hi⟩ := w457806 ρ _ r2
  obtain ⟨j, hj⟩ := w457806 ρ _ w080042
  refine ⟨i, j, ?_, ?_⟩
  · rw [← hi, ← hj]; ring
  · intro hij
    have heq : PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) =
        PeriodPair.weierstrassP L (L.ω₂ / 2) := by
      have := hj.trans (hij.trans hi.symm)
      linear_combination this
    have := w141456 L _ _ hn3 hn2 heq (d3.trans d2.symm)
    rw [add_sub_cancel_left] at this
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert this using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this

lemma w518036 {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (δ : K) (hδ : δ ≠ 0) :
    Real.exp (-Height.logHeight₁ δ) ≤ ‖ι δ‖ := by
  have h := w073201 ι δ⁻¹
  rw [Height.logHeight₁_inv, map_inv₀, norm_inv] at h
  have hpos : 0 < ‖ι δ‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hδ)
  have h2 : ‖ι δ‖⁻¹ ≤ Real.exp (Height.logHeight₁ δ) := (le_max_right _ _).trans h
  rw [Real.exp_neg]
  rw [inv_le_comm₀ hpos (Real.exp_pos _)] at h2
  exact h2

lemma w641148 (y ℓ : ℝ) (hℓ : 46000 ≤ ℓ) (hy : ℓ - 1 ≤ y) :
    6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) < Real.sinh (Real.pi * (y / 4)) := by
  have hpi := Real.pi_gt_three
  have hy0 : 45999 ≤ y := by linarith
  set E := Real.exp (ℓ / 40)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  have hF := Real.pow_div_factorial_le_exp (7 / 10 * y) (by linarith) 4
  norm_num [Nat.factorial] at hF
  have hx : ℓ / 40 + 7 / 10 * y ≤ Real.pi * (y / 4) := by nlinarith
  have w354342 : E * Real.exp (7 / 10 * y) ≤ Real.exp (Real.pi * (y / 4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hx
  have hneg : Real.exp (-(Real.pi * (y / 4))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ Real.pi * (y / 4) := by positivity
    linarith)
  rw [Real.sinh_eq]
  set P := (7 / 10 * y) ^ 4 / 24
  have hP : 12200 * (1 + y ^ 2) + 2 ≤ P := by
    simp only [P]
    have hy2 : 45999 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy0 2
    nlinarith
  have w203611 : E * P ≤ E * Real.exp (7 / 10 * y) :=
    mul_le_mul_of_nonneg_left (by simpa [P] using hF) (by linarith)
  have w238992 := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ E)
  nlinarith

end w733392.w556726.w537151

namespace w733392.w556726.w537151

open w733392.w556726 NumberField

lemma w266981 (L : PeriodPair) (hL : v354052 L) (w141456 : U.w679041) (c : ℂ) {K1 : Type} [Field K1]
    [NumberField K1] (ι : K1 →+* ℂ) (R : Fin 3 → K1) (B ℓ : ℝ)
    (hB : ∀ i, Height.logHeight₁ (R i) ≤ B)
    (w117693 : w069397 L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (R i))))
    (hℓ : 46000 ≤ ℓ) (hq : ‖L.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100))
    (hB' : 2 * B + (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 400) :
    ‖L.ω₂ / L.ω₁‖ ≤ ℓ := by
  by_contra hc
  push Not at hc
  obtain ⟨hy0, w795422, hT⟩ := hL
  set τ := L.ω₂ / L.ω₁ with hτ
  set y := τ.im
  have hn2 : ‖τ‖ ^ 2 = τ.re ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have w584730 : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp w795422).1 (abs_le.mp w795422).2
    linarith
  have w667311 : ℓ ^ 2 < ‖τ‖ ^ 2 := pow_lt_pow_left₀ hc (by linarith) two_ne_zero
  have w352298 : ℓ - 1 ≤ y := by
    have h : (ℓ - 1) ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) hy0.le two_ne_zero).mp h
  have w159705 : 4 ≤ y := by linarith
  have hS := w301682 L ⟨hy0, w795422, hT⟩ w159705
  obtain ⟨i, j, hd, w713276⟩ := w408646 L c w141456 (fun k => ι (R k)) w117693
  rw [hd] at hS
  have hδ : R j - R i ≠ 0 := by
    intro h; apply w713276; rw [sub_eq_zero.mp h]
  have w227763 : ι (R j) - ι (R i) = ι (R j - R i) := by rw [map_sub]
  have w800715 := w518036 ι _ hδ
  have w774704 : Height.logHeight₁ (R j - R i) ≤ ℓ / 400 := by
    have := Height.logHeight₁_sub_le (R j) (R i)
    rw [NumberField.totalWeight_eq_finrank] at this
    linarith [hB i, hB j]
  have w130709 : Real.exp (-(ℓ / 400)) ≤ ‖ι (R j) - ι (R i)‖ := by
    rw [w227763]; exact (Real.exp_le_exp.mpr (by linarith)).trans w800715
  set s := Real.sinh (Real.pi * (y / 4))
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have w423175 : ‖L.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 50) := by
    have e : Real.exp (ℓ / 50) = Real.exp (ℓ / 100) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hq 2
  have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 4 + y ^ 2 := by linarith
  have h1 : Real.exp (-(ℓ / 400)) * s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by
    calc Real.exp (-(ℓ / 400)) * s ≤ ‖ι (R j) - ι (R i)‖ * s :=
          mul_le_mul_of_nonneg_right w130709 hs.le
      _ ≤ 12 * (2 * ((1 + 252 * ‖τ‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := hS
      _ ≤ 12 * (2 * ((1 + 252 * (1 / 4 + y ^ 2)) * Real.exp (ℓ / 50))) := by gcongr
      _ = 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by ring
  have h2 : s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) * Real.exp (ℓ / 400) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ℓ / 400)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h3 : Real.exp (ℓ / 50) * Real.exp (ℓ / 400) ≤ Real.exp (ℓ / 40) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : s ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
    have hE := Real.exp_pos (ℓ / 40)
    calc s ≤ 24 * (64 + 252 * y ^ 2) * (Real.exp (ℓ / 50) * Real.exp (ℓ / 400)) := by linarith
      _ ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 40) := by gcongr
      _ ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
        have : 24 * (64 + 252 * y ^ 2) ≤ 6100 * (1 + y ^ 2) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hE.le
  have := w641148 y ℓ hℓ w352298
  linarith

lemma w661548 {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (k : Fin 9) :
    Height.logHeight₁ (w619250 l1 r k) ≤ Height.logHeight (w619250 l1 r) := by
  rw [Height.logHeight₁_eq_logHeight]
  have h := Height.logHeight_comp_le (![k, 0] : Fin 2 → Fin 9) (w619250 l1 r)
  convert h using 2
  funext j
  fin_cases j <;> rfl

lemma v250108 {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (i : Fin 3) :
    Height.logHeight₁ (r i) ≤ Height.logHeight (w619250 l1 r) := by
  fin_cases i
  · exact w661548 l1 r 6
  · exact w661548 l1 r 7
  · exact w661548 l1 r 8

end w733392.w556726.w537151

namespace w733392.w556726

open w733392.w556726.w537151 NumberField

theorem w537151.w884492 (w234689 : w840132) (w315701 : U.w851666) (w170737 : U.w036511) (w141456 : U.w679041) : w733392.w556726.A.w240517 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have he := w537151.w549476 w234689 w315701 w170737 l Λ ℓ K1 ι l1 r H
  obtain ⟨hl, hg, hh, hd, w006114⟩ := H
  have w372449 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := w733392.G.w373690 K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hg0 : 0 ≤ v818239 l1 := by
    by_contra hc; push Not at hc; nlinarith
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast w161285 Λ
  have w137266 : 1 ≤ Real.log (6 * (Λ.N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have w767044 : v750528 l1 Λ.N = 3 * v818239 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast w006114
  have w203211 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w110546 : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 26000 := by
    have : 26 * (Module.finrank ℚ K1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N := by
      rw [w767044]; nlinarith
    have h' : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ Module.finrank ℚ K1 :=
      mul_le_of_le_one_right w372449.le w203211
    nlinarith
  constructor
  ·
    refine w266981 Λ.L1 Λ.w950841 w141456 (v150566 l) ι ![0, 1, l1] (Height.logHeight₁ l1) ℓ ?_ ?_ hℓ he.1 ?_
    · intro i
      fin_cases i <;> simp [Height.logHeight₁_zero, Height.logHeight₁_one, hlh]
    · rw [Λ.w924319]
      simp [Fin.prod_univ_three, f, hl, mul_assoc]
    · rw [hb]
      have : (Module.finrank ℚ K1 : ℝ) * v818239 l1 ≤ (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N / 3 := by
        rw [w767044]; nlinarith
      nlinarith
  ·
    have w009678 : w069397 Λ.L2 (v150566 l) = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) := by
      rw [← hg]; simp [v885827.w249014, v885827.w683382]
    refine w266981 Λ.L2 Λ.w244363 w141456 (v150566 l) ι r (Height.logHeight (w619250 l1 r)) ℓ (v250108 l1 r) w009678
      hℓ he.2 ?_
    have w573381 : Height.logHeight (w619250 l1 r) ≤ (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N := by
      rw [div_le_iff₀ w372449] at hh; linarith
    nlinarith

theorem w537151.w079903 (hf : w733392.w556726.A.w240517) : w733392.w556726.A.w311539 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have hτ := (hf l Λ ℓ K1 ι l1 r H).1
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.w006114
  have hN := w342632 Λ
  have w595136 : (0 : ℝ) ≤ Λ.N := Nat.cast_nonneg _
  have w233337 : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (w026040 Λ.L2)
  have w038838 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (w026040 Λ.L1)
  have hA := (w300230 Λ.L2 Λ.w244363).1
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    linarith
  have w310437 : ‖Λ.L1.ω₂‖ ≤ ℓ * (Λ.N * ‖Λ.L2.ω₁‖) := by
    have e : Λ.L1.ω₂ = Λ.L1.ω₁ * (Λ.L1.ω₂ / Λ.L1.ω₁) := by field_simp [w026040 Λ.L1]
    rw [e, norm_mul]
    nlinarith [norm_nonneg (Λ.L1.ω₂ / Λ.L1.ω₁)]
  have row : ∀ (a b : ℤ) (w488775 : ℝ), ‖(a : ℂ) * Λ.L2.ω₁ + (b : ℂ) * Λ.L2.ω₂‖ ≤ w488775 * ‖Λ.L2.ω₁‖ →
      w488775 ≤ Λ.N * ℓ → |(a : ℝ)| ≤ 2 * Λ.N * ℓ ∧ |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
    intro a b w488775 h hB
    have h1 := (hA a b).trans h
    have h2 : Real.sqrt 3 / 2 * max |(a : ℝ)| |(b : ℝ)| ≤ w488775 :=
      le_of_mul_le_mul_right h1 w233337
    have h3 : max |(a : ℝ)| |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
      have hm : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg _)
      nlinarith
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  have w575353 := row (Λ.M 0 0) (Λ.M 0 1) Λ.N (by rw [← Λ.w646646]; exact hN) (by nlinarith)
  have r1 := row (Λ.M 1 0) (Λ.M 1 1) (ℓ * Λ.N) (by rw [← Λ.hM1]; linarith)
    (by rw [mul_comm])
  intro i j
  fin_cases i <;> fin_cases j
  · exact w575353.1
  · exact w575353.2
  · exact r1.1
  · exact r1.2

end w733392.w556726

namespace w733392.w556726

open w733392.w556726.w537151

theorem w805091 (w234689 : w840132) : w733392.w556726.A.w061739 := w081535 w234689 w926505 w527329

theorem w593597 (w234689 : w840132) : w733392.w556726.A.w400043 := w549476 w234689 w926505 w527329

theorem w009179 (w234689 : w840132) : w733392.w556726.A.w240517 := w884492 w234689 w926505 w527329 w498592

theorem w592513 (w234689 : w840132) : w733392.w556726.A.w311539 := w079903 (w009179 w234689)

end w733392.w556726
