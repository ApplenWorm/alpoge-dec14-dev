module

public import P.M81603
public import P.M99878

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

namespace w560912
open w903466
variable {L : Type*} [w694147 L]

private theorem w313425 (x y : w560912 L) (c d : ℝ) :
    w663959 (x.v933416 c) (y.v933416 d) = (w663959 x y).map fun p => (p.1 + c, p.2 + d) := by
  apply w562734; intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    w328518, w328518, ← w076839]
  congr 1; ext p; simp [Prod.le_def]

theorem w773476 (x y : w560912 L) (c : ℝ) :
    w663959 (x.v933416 c) y = (w663959 x y).map fun p => (p.1 + c, p.2) := by
  simpa only [w352774, add_zero] using w313425 x y c 0

private theorem w873038 (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem w648317 (x y : w560912 L) (a : ℝ) :
    w663959 (v777704 (x.step a)) y = (w663959 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) := by
  apply w562734; intro s b
  rw [map_measureReal_apply ((w873038 a measurable_const measurable_const).prodMk
    measurable_snd) (measurableSet_Ici.prod measurableSet_Ici), w340612]
  split_ifs with h0 h1
  on_goal 1 => rw [top_inf_eq, ← w509481 x y b]; congr 1
  on_goal 2 => rw [← w076839]; congr 1
  on_goal 3 => rw [bot_inf_eq, w694147.val_bot]; refine (congrArg _ ?_).trans measureReal_empty
  all_goals ext p; simp only [mem_preimage, mem_prod, mem_Ici, mem_univ, mem_empty_iff_false]
  all_goals split_ifs <;> grind

theorem w858248 (x y : w560912 L) : x.v463997 = ∫ p, p.1 ∂w663959 x y := by
  rw [v463997, ← w687610 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem w734201 (x y : w560912 L) : y.v463997 = ∫ p, p.2 ∂w663959 x y := by
  rw [v463997, ← w362420 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem w811940 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1) (w663959 x y) :=
  (w317781 x y).integrable (by norm_num)
theorem w495244 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.2) (w663959 x y) :=
  (w039952 x y).integrable (by norm_num)
theorem w074202 (x y : w560912 L) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) (w663959 x y) :=
  (w317781 x y).integrable_mul (w039952 x y)

theorem w129695 (x y : w560912 L) (c : ℝ) : w530770 (x.v933416 c) y = w530770 x y + c * y.v463997 := by
  rw [w360990, w360990, w773476, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (w074202 x y) ((w495244 x y).const_mul c),
    integral_const_mul, ← w734201 x]

theorem w744319 (x y : w560912 L) (c : ℝ) : w530770 x (y.v933416 c) = w530770 x y + c * x.v463997 := by
  rw [w044525, w129695, w044525]

theorem w787464 (c : ℝ) : (0 : w560912 L).v933416 c = const c :=
  w560912.ext (funext fun a => by simp only [w328518, w767154, w683294, sub_nonpos])

theorem w120078 (c : ℝ) (y : w560912 L) : w530770 (const c) y = c * y.v463997 := by
  rw [← w787464, w129695, w468558, zero_add]

theorem w669734 (x : w560912 L) (c : ℝ) : (x.v933416 c).v463997 = x.v463997 + c * v296260 L := by
  rw [w858248 _ x, w773476, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (w811940 x x) (integrable_const c), w650176, ← w858248, mul_comm]

theorem w323513 {x : w560912 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.v008408, a ∈ Icc (-R) R := by
  have hlo : x.v008408 (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, w600026, h₁]; simp [v296260]
  have w974735 : ∀ a > R, x.v008408 (Ici a) = 0 := fun a ha => by
    rw [← measureReal_eq_zero_iff, w212221, h₂ a ha, w694147.val_bot]
  have hhi : x.v008408 (Ioi R) = 0 := by
    refine measure_mono_null (fun a (h : R < a) => ?_)
      (measure_iUnion_null fun n : ℕ => w974735 (R + 1 / (n + 1))
        (lt_add_of_pos_right R (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) (measure_union_null hlo hhi))
  simpa only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_and_or, not_le] using ha

theorem w064075 (t : ℝ≥0) (x : w560912 L) : (t • x).v463997 = t * x.v463997 := by
  rw [v050755, w858248 _ (v563462 1 x), w895427, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, ← w858248]

theorem w315221 (x y : w560912 L) (a : ℝ) :
    w530770 (v777704 (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂w663959 x y := by
  rw [w360990, w648317, integral_map
    ((w873038 a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem w470132 (S : L) : (v777704 S).step 1 = S :=
  w429276 S one_pos le_rfl

theorem w011712 (x y : w560912 L) (a b : ℝ) :
    w530770 (v777704 (x.step a)) (v777704 (y.step b)) = val (x.step a ⊓ y.step b) := by
  rw [w315221, w240448 (v777704 (y.step b)) x, w648317,
    integral_map measurable_swap.aemeasurable
      (by exact (w873038 a measurable_snd measurable_const).aestronglyMeasurable),
    integral_map ((w873038 b measurable_const measurable_const).prodMk
      measurable_snd).aemeasurable (by exact ((w873038 a measurable_snd
        measurable_const).comp measurable_swap).aestronglyMeasurable), inf_comm, ← w076839,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1; ext p; by_cases a ≤ p.2 <;> by_cases b ≤ p.1 <;> simp [indicator, Prod.le_def, *]

theorem w229852 (S T : L) : w530770 (v777704 S) (v777704 T) = val (S ⊓ T) := by
  simpa only [w470132] using w011712 (v777704 S) (v777704 T) 1 1

theorem w226703 : v777704 (⊤ : L) = const 1 :=
  w560912.ext (funext fun a => by
    rw [w340612, w683294]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem w390320 : v777704 (⊥ : L) = 0 :=
  w560912.ext (funext fun a => by rw [w340612, w767154]; split_ifs <;> rfl)

theorem w489059 (S : L) : (v777704 S).v463997 = val S := by
  rw [← one_mul (v777704 S).v463997, ← w120078, ← w226703, w229852, top_inf_eq]

theorem w745794 : (0 : w560912 L).v463997 = 0 := by rw [← w390320, w489059, w694147.val_bot]

theorem w727818 (c : ℝ) : (const c : w560912 L).v463997 = c * v296260 L := by
  rw [← w787464, w669734, w745794, zero_add]

theorem w626534 (S : L) : w225675 (v777704 S) ^ 2 = val S := by
  rw [← w206583, w229852, inf_idem]

theorem w748461 (x : w560912 L) : w225675 x ^ 2 = ∫ a, a ^ 2 ∂x.v008408 := by
  rw [← w206583, w360990, w494806, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem w311355 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (x : w560912 L) :
    (v470658 f w573381 ht x).v008408 = x.v008408 :=
  w556583 _ fun a => by rw [w212221, w040377, w573381]

theorem w274516 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (x : w560912 L) :
    (v470658 f w573381 ht x).v463997 = x.v463997 := by
  simp only [v463997, w311355]

theorem w269363 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : w560912 L) : dist (v470658 f w573381 ht x) (v470658 f w573381 ht y) = dist x y := by
  have hl : w663959 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w663959 x y :=
    w562734 _ _ fun a b => by rw [w076839, w040377, w040377, ← hi, w573381]
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, w375710, w375710, hl]

theorem w600814 (x y : w560912 L) (c : ℝ) : dist (x.v933416 c) (y.v933416 c) = dist x y := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, w375710, w375710, w313425,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem w757145 {x : w560912 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    w225675 x ^ 2 ≤ R ^ 2 * v296260 L := by
  rw [w748461]
  calc ∫ a, a ^ 2 ∂x.v008408 ≤ ∫ _, R ^ 2 ∂x.v008408 :=
        integral_mono_ae (w292617 x).integrable_sq (integrable_const _)
          ((w323513 h₁ h₂).mono fun a ha => sq_le_sq' ha.1 ha.2)
    _ = R ^ 2 * v296260 L := by rw [integral_const, w501527, smul_eq_mul, mul_comm]

private theorem w350915 (x y : w560912 L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (w663959 x y)) := by
  refine Integrable.mono' (((w495244 x y).norm).comp_snd _) ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    split_ifs <;> simp

theorem w864124 (x y : w560912 L) (a b : ℝ) :
    IntervalIntegrable (fun c => w530770 (v777704 (x.step c)) y) volume a b := by
  rw [intervalIntegrable_iff]
  simp_rw [w315221]
  exact (w350915 x y (a ⊓ b) (a ⊔ b)).integral_prod_left

theorem w727992 {x : w560912 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤)
    (h₂ : ∀ a > R, x.step a = ⊥)
    (y : w560912 L) : w530770 x y = -R * y.v463997 + ∫ a in -R..R, w530770 (v777704 (x.step a)) y := by
  have hae : ∀ᵐ p ∂w663959 x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [w687610]; exact w323513 h₁ h₂)
  have w660186 : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    intro p hp
    have : (fun a : ℝ => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      funext a; simp [indicator, mem_Iic]
    rw [this, integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [w315221]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) => if a ≤ p.1 then p.2 else 0)
    (w350915 x y (-R) R), integral_congr_ae (hae.mono fun p hp => w660186 p hp),
    integral_add (w074202 x y) ((w495244 x y).const_mul R),
    integral_const_mul, ← w734201, w360990]
  ring

end w560912

end w357961
