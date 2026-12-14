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

theorem w773476 (x y : w560912 L) (c : ℝ) :
    w663959 (x.v933416 c) y = (w663959 x y).map fun p => (p.1 + c, p.2) :=
  w562734 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), w328518, ← w076839]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem w873038 (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem w648317 (x y : w560912 L) (a : ℝ) :
    w663959 (v777704 (x.step a)) y = (w663959 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  w562734 _ _ fun c b => by
    rw [map_measureReal_apply ((w873038 a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [w810909 _ h₀, top_inf_eq, ← w509481 x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [w429276 _ h₀ h₁, ← w076839]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [w768250 _ h₁, bot_inf_eq, w694147.val_bot, ← measureReal_empty (μ := w663959 x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem w858248 (x y : w560912 L) : x.v463997 = ∫ p, p.1 ∂w663959 x y := by
  rw [v463997, ← w687610 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem w734201 (x y : w560912 L) : y.v463997 = ∫ p, p.2 ∂w663959 x y := by
  rw [v463997, ← w362420 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem w811940 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1) (w663959 x y) :=
  (w317781 x y).integrable one_le_two
theorem w495244 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.2) (w663959 x y) :=
  (w039952 x y).integrable one_le_two
theorem w074202 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (w663959 x y) :=
  (w317781 x y).integrable_mul (w039952 x y)

theorem w129695 (x y : w560912 L) (c : ℝ) : w530770 (x.v933416 c) y = w530770 x y + c * y.v463997 := by
  rw [w360990, w360990, w773476, integral_map (by fun_prop) (by fun_prop), w734201 x y, ← integral_const_mul,
    ← integral_add (w074202 x y) ((w495244 x y).const_mul c)]
  simp only [add_mul]

theorem w744319 (x y : w560912 L) (c : ℝ) : w530770 x (y.v933416 c) = w530770 x y + c * x.v463997 := by
  rw [w044525, w129695, w044525]

theorem w787464 (c : ℝ) : (0 : w560912 L).v933416 c = const c := by
  ext a; simp [w767154, w683294]

theorem w120078 (c : ℝ) (y : w560912 L) : w530770 (const c) y = c * y.v463997 := by
  rw [← w787464, w129695, w468558, zero_add]

theorem w669734 (x : w560912 L) (c : ℝ) : (x.v933416 c).v463997 = x.v463997 + c * v296260 L := by
  rw [w858248 _ x, w773476, integral_map (by fun_prop) (by fun_prop), w858248 x x,
    integral_add (w811940 x x) (integrable_const c), integral_const, w650176, smul_eq_mul, mul_comm]

theorem w745794 : (0 : w560912 L).v463997 = 0 := by
  simpa [w087532] using (w120078 (L := L) 1 0).symm

theorem w727818 (c : ℝ) : (const c : w560912 L).v463997 = c * v296260 L := by
  rw [← w787464, w669734, w745794, zero_add]

theorem w064075 (t : ℝ≥0) (x : w560912 L) : (t • x).v463997 = t * x.v463997 := by
  simpa [w120078] using w659468 t (const 1) x

theorem w315221 (x y : w560912 L) (a : ℝ) : w530770 (v777704 (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂w663959 x y := by
  rw [w360990, w648317, integral_map
    ((w873038 a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem w470132 (S : L) : (v777704 S).step 1 = S := w429276 S one_pos le_rfl

theorem w011712 (x y : w560912 L) (a b : ℝ) :
    w530770 (v777704 (x.step a)) (v777704 (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (w873038 a measurable_const measurable_const)
  have law : w663959 y (v777704 (x.step a)) = (w663959 x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [w240448, w648317, Measure.map_map measurable_swap
      ((w873038 a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [w044525, w315221, law, integral_map hm.aemeasurable
    (w873038 b measurable_snd measurable_const).aestronglyMeasurable, ← w076839,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem w229852 (S T : L) : w530770 (v777704 S) (v777704 T) = val (S ⊓ T) := by
  simpa only [w470132] using w011712 (v777704 S) (v777704 T) 1 1

theorem w226703 : v777704 (⊤ : L) = const 1 := by
  ext a; simp only [w340612, w683294]; split_ifs with h h' <;> first | rfl | linarith

theorem w390320 : v777704 (⊥ : L) = 0 := by
  ext a; simp only [w340612, w767154, ite_self]

theorem w489059 (S : L) : (v777704 S).v463997 = val S := by
  simpa [w226703, w120078] using w229852 ⊤ S

theorem w626534 (S : L) : w225675 (v777704 S) ^ 2 = val S := by rw [← w206583, w229852, inf_idem]

theorem w748461 (x : w560912 L) : w225675 x ^ 2 = ∫ a, a ^ 2 ∂x.v008408 := by
  have diag : w663959 x x = x.v008408.map fun a => (a, a) := w562734 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← w212221]
    congr 1
    ext p
    simp
  rw [← w206583, w360990, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem w311355 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (x : w560912 L) : (v470658 f w573381 ht x).v008408 = x.v008408 :=
  w556583 _ fun a => by rw [w212221, w040377, w573381]

theorem w274516 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (x : w560912 L) :
    (v470658 f w573381 ht x).v463997 = x.v463997 := by rw [v463997, w311355, v463997]

theorem w269363 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : w560912 L) : dist (v470658 f w573381 ht x) (v470658 f w573381 ht y) = dist x y := by
  simp only [w299754, w282760, w919496.rel, w040377, ← hi, w573381]

theorem w600814 (x y : w560912 L) (c : ℝ) : dist (x.v933416 c) (y.v933416 c) = dist x y := by
  have shift : ∀ (x y : w560912 L) r, w282760 (x.v933416 c) (y.v933416 c) r = w282760 x y r := fun x y r => by
    rw [w282760, w282760, ← integral_sub_right_eq_self (fun a => w919496.rel (x.step a) (y.step (a - r))) c]
    simp only [w328518, sub_right_comm]
  simp only [w299754, shift]

theorem w323513 {x : w560912 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.v008408, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.v008408, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [w600026, h₁, v296260, sub_self]
  have high : ∀ᵐ a ∂x.v008408, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.v008408 (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [w212221, h₂ _ hq, w694147.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem w757145 {x : w560912 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    w225675 x ^ 2 ≤ R ^ 2 * v296260 L := by
  rw [w748461, ← w501527 x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (w292617 x).integrable_sq (integrable_const _) ?_
  filter_upwards [w323513 h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem w350915 (x y : w560912 L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (w663959 x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (w663959 x y)) :=
    (w495244 x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem w864124 (x y : w560912 L) (a b : ℝ) :
    IntervalIntegrable (fun c => w530770 (v777704 (x.step c)) y) volume a b := by
  simp only [w315221]
  exact ⟨(w350915 x y a b).integral_prod_left, (w350915 x y b a).integral_prod_left⟩

theorem w727992 {x : w560912 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : w560912 L) : w530770 x y = -R * y.v463997 + ∫ a in -R..R, w530770 (v777704 (x.step a)) y := by
  have range : ∀ᵐ p ∂w663959 x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [w687610]; exact w323513 h₁ h₂)
  have inner : ∀ᵐ p ∂w663959 x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [w315221]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (w350915 x y (-R) R),
    integral_congr_ae inner, integral_add (w074202 x y) ((w495244 x y).const_mul R),
    integral_const_mul, ← w734201, ← w360990]
  ring

end w560912

end w357961
