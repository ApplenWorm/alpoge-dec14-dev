import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M92631
import P.M86112
import P.M85741
import P.M36828
import P.M81346
import P.M30315

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem w490156 (x : ℝ) : w527396 x * w527396 x = 1 := by
  unfold w527396; split_ifs <;> norm_num

private theorem w851136 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    w194233 A x * w194233 A x = 1 := by
  unfold w194233
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ w490156 _

private theorem w364217 (x : ℝ) : w527396 x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold w527396
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem w293386 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    w284053 K A (s.re : ℂ) = (((w284053 K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [w284053]

private theorem w168406 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    ((‖(t : ℂ) ^ (w284053 K A s - 1) *
        (w252402 A y * w745677 A a (fun v ↦ t * w894021 y v))‖ : ℝ) : ℂ) =
      w194233 A a * ((t : ℂ) ^ (w284053 K A (s.re : ℂ) - 1) *
        (w252402 A y * w745677 A a (fun v ↦ t * w894021 y v))) := by
  have h1 : w284053 K A (s.re : ℂ) - 1 = (((w284053 K A s).re - 1 : ℝ) : ℂ) := by
    rw [w293386]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow ht.le]
  simp only [w252402, w745677, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Complex.norm_exp, norm_prod, Complex.sub_re, Complex.one_re]
  have h2 : w194233 A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold w194233; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ w364217 _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

section
open scoped Classical

private theorem w734338 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (w284053 K A s - 1) *
        (w252402 A p.2 * w745677 A a (fun v ↦ p.1 * w894021 p.2 v))‖ₑ
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * w956968 A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|Algebra.norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hI := (w590431 A s hs a ha).1
  have w029152 := (w590431 A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Set.Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (w284053 K A s - 1) *
        (w252402 A p.2 * w745677 A a (fun v ↦ p.1 * w894021 p.2 v))‖ : ℝ) : ℂ) =
      w194233 A a * ((p.1 : ℂ) ^ (w284053 K A (s.re : ℂ) - 1) *
        (w252402 A p.2 * w745677 A a (fun v ↦ p.1 * w894021 p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact w168406 A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (w284053 K A s - 1) *
        (w252402 A p.2 * w745677 A a (fun v ↦ p.1 * w894021 p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * w956968 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, w029152]
    linear_combination (((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * w956968 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * w851136 A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (w284053 K A s - 1) *
        (w252402 A p.2 * w745677 A a (fun v ↦ p.1 * w894021 p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hc, ofReal_norm, enorm_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

end

private theorem w244865 (A : Finset {v : InfinitePlace K // v.IsReal}) (b : K) :
    Continuous (fun p : ℝ × logSpace K ↦
      w252402 A p.2 * w745677 A b (fun v ↦ p.1 * w894021 p.2 v)) := by
  have hl := w775379 (K := K)
  unfold w252402 w745677 w894021
  fun_prop

private theorem w784850 (A : Finset {v : InfinitePlace K // v.IsReal}) (c : ℂ) (b : K) :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (w252402 A p.2 * w745677 A b (fun v ↦ p.1 * w894021 p.2 v))) :=
  ((Complex.measurable_ofReal.comp measurable_fst).pow_const c).mul
    (w244865 A b).measurable

private instance w679571 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem w394725 (x : K) (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

theorem w410752 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * w194233 A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ w376062 (S : Set K) w A t - w004386 K w A) (w284053 K A s) ∧
    mellin (fun t ↦ w376062 (S : Set K) w A t - w004386 K w A) (w284053 K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * w956968 A s *
        w801888 (S : Set K) (fun a ↦ w a * w194233 A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (w284053 K A s - 1) *
    (w252402 A p.2 * w745677 A b (fun v ↦ p.1 * w894021 p.2 v))) with w281082
  have w723505 : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (w784850 A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [w281082]
    rw [w881061, ← hunit ε a ha]
    ring
  have w745081 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * w956968 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [w281082, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp only [← enorm_mul]
    rw [w734338 A s hs0 a (w394725 _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [w745081]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * w956968 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (w231954 S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := w423756 (volume.restrict (Set.Ioi 0)) S G
    (fun b ↦ (w723505 b).aestronglyMeasurable) hinv hfin
  have hU' := w743959 (volume.restrict (Set.Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (w723505 b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (Set.univ ×ˢ w068149 K) =
      (volume.restrict (Set.Ioi 0)).prod (volume.restrict (w068149 K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have w351264 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (w068149 K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have w857782 := integral_tsum (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (w068149 K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (w723505 b).aestronglyMeasurable) w351264
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (w068149 K))) := fun b ↦
    ⟨(w723505 b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (w068149 K)))) b)
      (lt_top_iff_ne_top.mpr w351264)⟩
  have w944431 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫ p, G b p ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (w068149 K))) =
        ∫ t, ∫ y, G b (t, y) ∂(volume.restrict (w068149 K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (w068149 K))) (volume.restrict (Set.Ioi 0)) :=
    fun b ↦ (w723505 b).aestronglyMeasurable.integral_prod_right'
  have w009850 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (w068149 K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (w068149 K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ lintegral_prod _ (w723505 b).enorm.aemeasurable
  have w072431 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (w068149 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top w351264 (ENNReal.tsum_le_tsum fun b ↦ by
      rw [w009850]; exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have w828013 := integral_tsum hgm w072431
  have w045339 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (w068149 K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (w723505 b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (w068149 K)))
      fun b ↦ ((w723505 b).enorm.lintegral_prod_right').aemeasurable]
    simp only [← w009850]
    exact w351264
  have w167635 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (t : ℂ) ^ (w284053 K A s - 1) • (w376062 (S : Set K) w A t - w004386 K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (w068149 K)) := by
    filter_upwards [w045339, ae_restrict_mem measurableSet_Ioi] with t w038255 w342257
    have ht : (0 : ℝ) < t := w342257
    have hc : (t : ℂ) ^ (w284053 K A s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have w417284 : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (w284053 K A s - 1) *
        (w b * (w252402 A y * w745677 A b (fun v ↦ t * w894021 y v))) := fun b y ↦ by
      simp only [w281082]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (w068149 K)) =
        ‖(t : ℂ) ^ (w284053 K A s - 1)‖ₑ * ∫⁻ y in w068149 K,
          ‖w b * (w252402 A y * w745677 A (b : K) (fun v ↦ t * w894021 y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [w417284, enorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in w068149 K,
        ‖w b * (w252402 A y * w745677 A (b : K) (fun v ↦ t * w894021 y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (enorm_ne_zero.mpr hc)] at w038255
      exact lt_irrefl _ w038255
    rw [w666121 S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [w417284]
    exact (integral_const_mul _ _).symm
  have w596787 : mellin (fun t ↦ w376062 (S : Set K) w A t - w004386 K w A) (w284053 K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (w068149 K))
        ∂(volume.restrict (Set.Ioi 0)) := integral_congr_ae w167635
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (w284053 K A s - 1) •
        (w376062 (S : Set K) w A t - w004386 K w A)) (Set.Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((w284786 S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (w284053 K A s - 1) • (w376062 (S : Set K) w A t - w004386 K w A)‖ₑ
          ∂(volume.restrict (Set.Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (w068149 K))‖ₑ
          ∂(volume.restrict (Set.Ioi 0)) := lintegral_congr_ae (w167635.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (w068149 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (w068149 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr w072431
  · rw [w596787, w828013]
    simp only [← w944431]
    rw [← w857782, hU]
    have w292498 : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * w956968 A s *
            ((w a * w194233 A a) * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [w281082]
      rw [integral_const_mul, (w590431 A s hs0 a (w394725 _ a.2.2)).2]
      ring
    rw [tsum_congr w292498, tsum_mul_left]
    rfl


end w838313

end v648205
