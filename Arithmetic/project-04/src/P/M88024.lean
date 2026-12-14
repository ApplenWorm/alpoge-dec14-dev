module

public import P.M93406

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace w357961.w421636
open v747052 v747052.Sub v556251
variable {T : v556251} {n : T.tov747052.Sub Unit}

theorem w500009 {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun h measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.tov747052.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.w857491 (-r) B)).toReal

theorem w595693 (A B : T.tov747052.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem w316999 (A B : T.L Unit) (r : ℝ) : w919496.rel A (w529494.shift r B) = drop A.1 B.1 r := by
  have e : (w529494.shift r B).1 = T.w857491 (-r) B.1 := by rw [T.w056433, neg_neg]; rfl
  rw [drop, ← e, ← T.w961613, ← w012649 inf_le_left]
  exact (w629995 A.2 (A ⊓ w529494.shift r B).2).symm

theorem w888895 (x x' : T.tow738040.X) (r : ℝ) : v887503.w282760 x x' r = drop x.pt.1 x'.pt.1 r := w316999 _ _ r

theorem w068554 : (w529494.base : T.L Unit).1 = T.o := v747052.Sub.w972527 T.o

variable {A A' B B' : T.tov747052.Sub Unit}

theorem v493677 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, w033000 (T.w455080 _ hB)]

theorem w528225 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (w306537 (T.w455080 _ hA) (w366062 (-r) hB))
    (T.w895721 A (w884251 (neg_le_neg h) (T.w455080 _ hB)))

theorem w248310 (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.w857491 (-a) T.o) (h' : T.w857491 b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.w455080 _ (w691356 (T := T))
  have : A ≤ T.w857491 (-r) B :=
    calc A ≤ T.w857491 (-r + b) T.o := h.trans (w884251 (by linarith) ho)
      _ ≤ T.w857491 (-r) B := by
        rw [w571527 _ _ ho]
        exact (w369498 _ (T.w647272 _ _ ho) (T.w455080 _ hB)).2 h'
  rw [drop, T.w644840 this, ENNReal.toReal_zero]

def v779970 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.w857491 φ T.o ≤ n) (h' : n ≤ T.w857491 (-φ) T.o) : T.tow738040.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.w056433 (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((w033000 (T.w455080 _ hn)).ge.trans (w884251 (neg_nonpos.2 hs) (T.w455080 _ hn))).trans this.le
  w342715 := by
    simp only [w316999, w068554]
    exact w500009 (w528225 hn w691356) (a := φ + 0) fun r =>
      w248310 w691356 h' (w033000 (T.w455080 _ w691356)).le
  w217880 := by
    simp only [w316999, w068554]
    refine w500009 (w528225 w691356 hn) (a := 0 + φ) fun r => w248310 hn ?_ h
    rw [neg_zero, w033000 (T.w455080 _ w691356)]

theorem w075919 (x x' : T.tow738040.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.w616425, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := v887503.w254733 x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, w888895, v493677 x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem v930172 (x x' : T.tow738040.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [v887503.w299754, w888895]

theorem w999721 (x x' : T.tow738040.X) {φ : ℝ} (h₁ : T.w857491 φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.w857491 (-φ) T.o)
    (h₁' : T.w857491 φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.w857491 (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := w488782 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (w595693 _ _ r) (w595693 _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← v493677 x'.pt.2, ← v493677 x.pt.2]
        exact add_le_add (w528225 x.pt.2 x'.pt.2 (le_of_lt hr)) (w528225 x'.pt.2 x.pt.2 (le_of_lt hr))
      · have w240091 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), w248310 x'.pt.2 h₂ h₁' w240091,
          w248310 x.pt.2 h₂' h₁         w240091, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [v930172, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.tow738040.X) (φ : ℕ) : T.tow738040.X :=
  v779970 (n := x.pt.1 ⊓ T.w857491 (-(φ : ℝ)) T.o ⊔ T.w857491 φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (w366062 _ w691356)) (w366062 _ w691356)) le_sup_right
    (sup_le inf_le_right (w884251 (neg_le_self φ.cast_nonneg) (T.w455080 _ w691356)))

theorem w107807 (x : T.tow738040.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.w857491 (-(φ : ℝ)) T.o ⊔ T.w857491 φ T.o := rfl

theorem w716128 (x : T.tow738040.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, v747052.Sub.w972527, w107807]
  rw [add_comm, T.w513545 inf_le_left]
  exact add_le_add ((T.w895721 _ le_sup_left).trans_eq (T.w961613 _ _)) le_rfl

theorem w324746 (x : T.tow738040.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.w455080 _ (w691356 (T := T))
  have hx := T.w455080 _ x.pt.2
  have hxr : x.pt.1 ≤ T.w857491 (-r) x.pt.1 := (w033000 hx).ge.trans (w884251 (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (w306537 ho (w366062 _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (w306537 hx (w366062 _ w691356)) ?_)
  · rw [w107807, T.w513545 (inf_le_left.trans hxr)]
    exact T.w473026 (T.w181628 _ φ.cast_nonneg _ ho) _
  · rw [← T.w961613 x.pt.1 (T.w857491 (-r) T.o)]
    refine T.w895721 _ ?_
    rw [w107807, w268126 _ ((T.C _).inf_mem hx (T.w647272 _ _ ho)) (T.w647272 _ _ ho), w328765 _ hx (T.w647272 _ _ ho),
      ← w571527 _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (w884251 (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem w607044 (x : T.tow738040.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.w342715
    have h₂ := x.w217880
    simp only [w316999, w068554] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (w528225 (trunc x φ).pt.2 x.pt.2).add (w528225 x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (w595693 _ _ r) (w595693 _ _ r)
  have w579418 : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (w716128 x)).congr fun φ => ?_
    rw [v493677 x.pt.2, v493677 (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (w306537 (T.w455080 _ (trunc x φ).pt.2) x.pt.2) (w306537 (T.w455080 _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact w324746 x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) w579418))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [v930172, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end w357961.w421636
