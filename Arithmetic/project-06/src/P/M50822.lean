import P.M39189
import P.M28107
import P.M91635

noncomputable section
namespace w439130.w906888
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem w643381 : 2 ≤ w640820 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp (w904142 F)
  have w469865 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  unfold w640820
  nlinarith

theorem w029619 : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

theorem w666936 : 3 * w640820 F ≤ Real.exp (2 * w697787 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := w904142 F
  have hx : Real.exp (w836812 F) ≤ Real.exp (2 * w836812 F) := Real.exp_le_exp.2 (by linarith)
  have w469865 : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * Real.log (finrank ℚ F)) := by
    rw [show (2 : ℝ) * Real.log (finrank ℚ F) = ((2 : ℕ) : ℝ) * Real.log (finrank ℚ F) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc 3 * w640820 F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) := by
        unfold w640820; ring
    _ ≤ Real.exp 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * w836812 F) := by
        gcongr
        exact w029619
    _ = Real.exp (2 + 2 * Real.log (finrank ℚ F) + 2 * w836812 F) := by
        rw [Real.exp_add, Real.exp_add, w469865]
    _ ≤ Real.exp (2 * w697787 F) := Real.exp_le_exp.2 (by unfold w697787; nlinarith)

theorem w833657 (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) :
    ∃ x z : 𝓞 F, x ≠ 0 ∧ (z : F) = t * x ∧
      (∀ w : InfinitePlace F, w640820 F * Real.exp (w351061.ht t) ≤ 2 * w (x : F) ∧
        w (x : F) ≤ 3 * w640820 F * Real.exp (w351061.ht t)) ∧
      w351061.ht t - Real.log 2 ≤ w370835 x ∧
      (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * w640820 F) ^ finrank ℚ F := by
  classical
  have w372449 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < w640820 F := lt_of_lt_of_le two_pos w643381
  obtain ⟨a', c', w926726, w157548⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero w926726
  have w662915 : (a' : F) / (c' : F) = t := w157548
  have w041378 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have w630299 : (a' : F) = t * c' := by rw [← w662915]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, w513829⟩ := (Ideal.dvd_iff_le).2 hle
  have w603944 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w173942 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at w513829; exact w603944 w513829
  have w564942 : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at w513829; exact w603944 w513829
  have w452859 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = t * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [w513829]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ w041378
    rw [hz', w630299]; ring
  have w533056 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => w173942 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have w744772 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => w564942 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : w439130.F.w370835 c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [w513829, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold w439130.F.w370835
    rw [← Real.log_mul w744772.ne' w533056.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  set h := w351061.ht t with w730680
  set S := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS2 : S ≤ finrank ℚ F * Real.log 2 := by
    calc S ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le one_le_two (ht w))
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have w203289 := w439130.F.w558565 F a' c' hc0
  rw [w662915, hnorm] at w203289
  have w774704 : (finrank ℚ F : ℝ) * h = Real.log (Ideal.absNorm J : ℝ) + S := by linarith
  set w247045 : InfinitePlace F → ℝ := fun w => Real.exp (h - Real.log (max 1 (w t))) with w226332
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (h - Real.log (max 1 (w t))) = finrank ℚ F * h - S := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have w728137 : ∏ w, w247045 w ^ w.mult = Real.exp (finrank ℚ F * h - S) := by
    rw [← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul]
  have w931146 : ∀ w, w247045 w ≤ Real.exp h := fun w =>
    Real.exp_le_exp.2 (by have := Real.log_nonneg (le_max_left 1 (w t)); linarith)
  have w575091 : ∀ w, Real.exp h ≤ 2 * w247045 w := by
    intro w
    have hm : 0 < max 1 (w t) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have e : w247045 w = Real.exp h / max 1 (w t) := by
      simp only [w226332]; rw [Real.exp_sub, Real.exp_log hm]
    rw [e, mul_div_assoc', le_div_iff₀ hm]
    have := max_le one_le_two (ht w)
    have := Real.exp_pos h
    nlinarith
  have w725057 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact w173942
  obtain ⟨u, hu, w766263⟩ := w913053 F (J : FractionalIdeal (𝓞 F)⁰ F) w247045 w725057 (fun w => Real.exp_pos _) (by
    rw [FractionalIdeal.coeIdeal_absNorm, w728137, show (finrank ℚ F : ℝ) * h - S = Real.log (Ideal.absNorm J : ℝ) by
      linarith, Real.exp_log w533056]
    push_cast; exact le_rfl)
  obtain ⟨x, hxJ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  obtain ⟨z, hz⟩ := w452859 x hxJ
  have hxw : ∀ w : InfinitePlace F, w640820 F * Real.exp h ≤ 2 * w (x : F) ∧
      w (x : F) ≤ 3 * w640820 F * Real.exp h := by
    intro w
    obtain ⟨h1, h2⟩ := w766263 w
    have a1 := mul_le_mul_of_nonneg_left (w575091 w) hμ.le
    have a2 := mul_le_mul_of_nonneg_left (w931146 w) (by positivity : (0 : ℝ) ≤ 3 * w640820 F)
    exact ⟨by nlinarith, by nlinarith⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have := (hxw (Classical.arbitrary _)).1
    rw [h0] at this
    simp at this
    have := Real.exp_pos h
    nlinarith
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx0
  have hzx : (z : F) / (x : F) = t := by rw [hz, mul_div_assoc, div_self hxF, mul_one]
  have w392273 := w439130.F.w558565 F z x hx0
  rw [hzx] at w392273
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx0 (h0 x (by simp))
  have w864171 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have w276159 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have w448870 : 0 < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx0)
  have w055540 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast; rfl
  refine ⟨x, z, hx0, hz, hxw, ?_, ?_⟩
  ·
    have w800715 : (finrank ℚ F : ℝ) * (h - Real.log 2) ≤ w439130.F.w370835 x := by nlinarith
    unfold w370835 w439130.v023688
    rw [le_div_iff₀ w372449]
    refine le_trans ?_ (Real.log_le_log w448870 (le_max_right _ _))
    unfold w439130.F.w370835 at w800715
    linarith
  ·
    have w974735 : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ (3 * w640820 F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
      calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, (3 * w640820 F * w247045 w) ^ w.mult :=
            Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _)
              (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (w766263 w).2 _)
        _ = (3 * w640820 F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
            rw [Finset.prod_congr rfl (fun w _ => mul_pow (3 * w640820 F) (w247045 w) w.mult), Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, w728137]
    have w621234 : Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = w439130.F.w370835 x + S - finrank ℚ F * h := by
      linarith
    have e : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| * Real.exp (S - finrank ℚ F * h) := by
      rw [← Real.exp_log w864171, w621234, ← Real.exp_log w448870]
      unfold w439130.F.w370835
      rw [← Real.exp_add]; ring_nf
    rw [e, w055540]
    calc (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * Real.exp (S - finrank ℚ F * h)
        ≤ (3 * w640820 F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) * Real.exp (S - finrank ℚ F * h) :=
          mul_le_mul_of_nonneg_right w974735 (Real.exp_pos _).le
      _ = (3 * w640820 F) ^ finrank ℚ F := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

end w439130.w906888
