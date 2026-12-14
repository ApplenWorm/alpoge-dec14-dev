import P.M34108
import P.M44107
import P.M52525
import P.M10255
import P.M12761
import P.M91635

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w439130.Flat.v033979
open NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace v304901

variable {F : Type} [Field F] [NumberField F]

theorem w430915 : w569765 F ≠ ⊥ := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD (le_bot_iff.1 (h ▸ Ideal.le_radical))
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hD h
  · exact hR h

theorem w562681 :
    Real.log (Ideal.absNorm (w569765 F)) ≤ 2 * (finrank ℚ F * w836812 F) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w547519 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs :=
    NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F)
  have w348293 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    rw [w547519]; exact Int.natAbs_pos.2 (discr_ne_zero F)
  have hR : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd w348293 (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have w157310 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical :=
    Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact fun h => (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)) (le_bot_iff.1 (h ▸ Ideal.le_radical)))
  have w463900 : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) = finrank ℚ F * w836812 F := by
    rw [w836812, w547519, Nat.cast_natAbs, Int.cast_abs, mul_div_cancel₀ _ hd.ne']
  unfold w569765
  rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast w348293.ne') (by exact_mod_cast w157310.ne'), w463900]
  have : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical) ≤ finrank ℚ F * w836812 F := by
    rw [← w463900]
    exact Real.log_le_log (by exact_mod_cast w157310) (by exact_mod_cast hR)
  linarith

end v304901


open v304901 w439130.w906888.w042895.v999155.w668278 w439130.w906888.w735106.v105787.w147839 in
theorem w133114 : w769395 := by
  intro hB F _ _ x hx0 hx1
  have hP : w439130.w000119.w730886 := w439130.w000119.w659480 w439130.F.w558565
  obtain ⟨w680299, w989617, -⟩ := w439130.w906888.w042895.v999155.w570291 F
  obtain ⟨p, q, w190203, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero w190203
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have w674725 : (q : F) ≠ 0 := by exact_mod_cast hq
  have w675870 : (p : F) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have w752818 : (q : F) - p ≠ 0 := by
    intro h; apply hx1; rw [sub_eq_zero] at h; rw [h, div_self w675870]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < w640820 F := by linarith
  have w774704 : 0 ≤ w351061.ht ((p : F) / q) := by unfold w351061.ht; positivity
  have w596599 : 0 ≤ w399445 2 F := by unfold w399445; positivity
  have w931902 : ∀ w : InfinitePlace F, 0 < max (w (p : F)) (w (q : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 w674725)
  have w286148 := hP F p q hq
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨N, w902749⟩ : ∃ N : InfinitePlace F → ℝ, N = fun w => Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2 -
      Real.log (w640820 F) - Real.log (max (w (p : F)) (w (q : F)))) := ⟨_, rfl⟩
  have hNM : ∀ w, w640820 F * N w * max (w (p : F)) (w (q : F)) =
      Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) := by
    intro w
    rw [w902749]; dsimp only
    rw [Real.exp_sub (w351061.ht ((p : F) / q) + w399445 2 F - 2 - Real.log (w640820 F)),
      Real.exp_sub (w351061.ht ((p : F) / q) + w399445 2 F - 2), Real.exp_log hμ, Real.exp_log (w931902 w)]
    have := (w931902 w).ne'
    field_simp
  have w728137 : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * (w399445 2 F - 2 - Real.log (w640820 F))) *
      ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)⁻¹ := by
    rw [w902749]
    calc ∏ w : InfinitePlace F, Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2 -
          Real.log (w640820 F) - Real.log (max (w (p : F)) (w (q : F)))) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (w351061.ht ((p : F) / q) + w399445 2 F - 2 -
          Real.log (w640820 F) - Real.log (max (w (p : F)) (w (q : F))))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (w351061.ht ((p : F) / q) + w399445 2 F - 2 -
          Real.log (w640820 F) - Real.log (max (w (p : F)) (w (q : F))))) := (Real.exp_sum _ _).symm
      _ = Real.exp (finrank ℚ F * (w399445 2 F - 2 - Real.log (w640820 F)) -
            Real.log ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)) := by
          congr 1
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
          linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (w308159 hq), div_eq_mul_inv]
  have w901280 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := w735100 hq
  have w173942 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (w569765 F : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero w901280) (FractionalIdeal.coeIdeal_ne_zero.2 w430915)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (w569765 F : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [w728137, map_mul, Rat.cast_mul, w612621, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpos : (0 : ℝ) < Ideal.absNorm (w569765 F) := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w430915)
    have w196687 : Real.log (w640820 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + w836812 F := by
      unfold w640820
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_exp]
      push_cast; ring
    have w667311 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have w760782 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have key : 2 * w836812 F ≤ w399445 2 F - 2 - Real.log (w640820 F) := by
      rw [w196687]; unfold w399445; push_cast
      nlinarith [sq_nonneg (Real.log (finrank ℚ F))]
    have hle : ((Ideal.absNorm (w569765 F) : ℕ) : ℝ) ≤
        Real.exp (finrank ℚ F * (w399445 2 F - 2 - Real.log (w640820 F))) := by
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 (le_trans w562681 ?_)
      nlinarith [mul_le_mul_of_nonneg_left key hd.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Nat.cast_nonneg _)))
  obtain ⟨u, hu, hw⟩ := hB F _ N w173942 (fun w => by rw [w902749]; exact Real.exp_pos _) hnorm
  have w337794 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (w569765 F : FractionalIdeal (𝓞 F)⁰ F) *
      (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) = (w569765 F : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_right_comm, inv_mul_cancel₀ w901280, one_mul]
  have w903681 : ∀ y : 𝓞 F, y ∈ Ideal.span {p, q} → u * y ∈ (w569765 F : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← w337794]
    exact FractionalIdeal.mul_mem_mul hu ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩)
  obtain ⟨a, w073567, ha⟩ := (FractionalIdeal.mem_coeIdeal _).1 (w903681 p (Ideal.subset_span (by simp)))
  obtain ⟨c, w916902, hc⟩ := (FractionalIdeal.mem_coeIdeal _).1 (w903681 q (Ideal.subset_span (by simp)))
  have ha' : (a : F) = u * p := ha
  have hc' : (c : F) = u * q := hc
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have w128625 : ∀ w, 0 < N w := fun w => by rw [w902749]; exact Real.exp_pos _
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    nlinarith [w128625 w₀]
  have hU : ∀ w : InfinitePlace F, Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) ≤
      w u * max (w (p : F)) (w (q : F)) ∧ w u * max (w (p : F)) (w (q : F)) ≤
      3 * Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) := by
    intro w
    rw [← hNM w]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (w931902 w).le,
      by nlinarith [mul_le_mul_of_nonneg_right (hw w).2 (w931902 w).le]⟩
  have hwa : ∀ w : InfinitePlace F, w (a : F) = w u * w (p : F) := fun w => by rw [ha', map_mul]
  have hwc : ∀ w : InfinitePlace F, w (c : F) = w u * w (q : F) := fun w => by rw [hc', map_mul]
  have w648998 : ∀ w : InfinitePlace F, max (w (a : F)) (w (c : F)) = w u * max (w (p : F)) (w (q : F)) :=
    fun w => by rw [hwa, hwc, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have w536176 : ∀ w : InfinitePlace F, w (a : F) ≤ 3 * Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) :=
    fun w => le_trans (by rw [← w648998]; exact le_max_left _ _) (hU w).2
  have w431614 : ∀ w : InfinitePlace F, w (c : F) ≤ 3 * Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) :=
    fun w => le_trans (by rw [← w648998]; exact le_max_right _ _) (hU w).2
  have w994347 : ((c - a : 𝓞 F) : F) = (c : F) - a := by push_cast; ring
  have hwb : ∀ w : InfinitePlace F, w ((c - a : 𝓞 F) : F) ≤ w (c : F) + w (a : F) := by
    intro w
    rw [w994347, sub_eq_add_neg]
    calc w ((c : F) + -(a : F)) ≤ w (c : F) + w (-(a : F)) := AbsoluteValue.add_le _ _ _
      _ = w (c : F) + w (a : F) := congrArg (w (c : F) + ·) (AbsoluteValue.map_neg w.1 (a : F))
  have hca : ∀ w : InfinitePlace F, w (c : F) ≤ w (a : F) + w ((c - a : 𝓞 F) : F) := by
    intro w
    have : (c : F) = (a : F) + ((c - a : 𝓞 F) : F) := by rw [w994347]; ring
    calc w (c : F) = w ((a : F) + ((c - a : 𝓞 F) : F)) := by rw [← this]
      _ ≤ _ := AbsoluteValue.add_le _ _ _
  have w965683 : 0 ≤ w351061.ht ((p : F) / q) + w399445 2 F := by linarith
  have he : Real.exp (w351061.ht ((p : F) / q) + w399445 2 F) =
      Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he1 := Real.exp_one_gt_d9
  have w076856 := Real.exp_pos (w351061.ht ((p : F) / q) + w399445 2 F - 2)
  have w911673 : 6 * Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) ≤
      Real.exp (w351061.ht ((p : F) / q) + w399445 2 F) := by
    have w353514 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he1
    have w223927 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [w353514]
    rw [he, mul_comm 6]; exact mul_le_mul_of_nonneg_left w223927 w076856.le
  have hlh : ∀ z : 𝓞 F, (∀ w : InfinitePlace F, w (z : F) ≤ 6 * Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2)) →
      w168457 z ≤ w351061.ht ((p : F) / q) + w399445 2 F := by
    intro z hz
    have := w212577 (Real.one_le_exp w965683) (w174658 fun w => (hz w).trans w911673)
    rwa [Real.log_exp] at this
  have hac : a + (c - a) = c := add_sub_cancel a c
  refine ⟨a, c - a, ⟨?_, ?_⟩, ⟨w073567, Ideal.sub_mem _ w916902 w073567⟩, ⟨?_, ?_, ?_, ?_⟩, fun w => ?_⟩
  · rw [hac, hc', ha']
    field_simp
  · rw [hac]
    intro h
    have h' : ((a * (c - a) * c : 𝓞 F) : F) = 0 := by rw [h]; rfl
    have w713276 : u * p * (u * (q - p)) * (u * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 w675870) (mul_ne_zero hu0 w752818)) (mul_ne_zero hu0 w674725)
    apply w713276
    rw [← h']
    push_cast
    simp only [ha, hc, ha', hc']
    ring
  · exact hlh a fun w => by linarith [w536176 w]
  · exact hlh (c - a) fun w => by linarith [hwb w, w536176 w, w431614 w]
  · rw [hac]; exact hlh c fun w => by linarith [w431614 w]
  · linarith
  · have hE : Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 3) * 2 ≤
        Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) := by
      have : Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 2) =
          Real.exp (w351061.ht ((p : F) / q) + w399445 2 F - 3) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [Real.exp_pos (w351061.ht ((p : F) / q) + w399445 2 F - 3)]
    by_contra hlt
    push_neg at hlt
    have h1 := (max_lt_iff.1 hlt).1
    have h2 := (max_lt_iff.1 hlt).2
    have h3 := hca w
    have h4 := (hU w).1
    rw [← w648998] at h4
    rcases le_max_iff.1 h4 with h5 | h5 <;> linarith

end w439130.Flat.v033979
