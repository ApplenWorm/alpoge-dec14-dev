module

public import P.M83562

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

variable {x x' : w560912 L}

theorem w584887 (h : w880964 x x') (z : w560912 L) : w746031 x x' z ↔ w530770 z x + w530770 z x' = 0 := by
  have split : ∀ a, (w530770 (v777704 (z.step a)) x - if a ≤ 0 then x.v463997 else 0) +
      (w530770 (v777704 (z.step a)) x' - if a ≤ 0 then x'.v463997 else 0) =
      w530770 (v777704 (z.step a)) x + w530770 (v777704 (z.step a)) x' := fun a => by
    rw [w182818 h]
    split_ifs <;> ring
  have int : Integrable fun a => w530770 (v777704 (z.step a)) x + w530770 (v777704 (z.step a)) x' :=
    ((w527455 z x).add (w527455 z x')).congr (.of_forall split)
  have w776518 : w530770 z x + w530770 z x' = ∫ a, (w530770 (v777704 (z.step a)) x + w530770 (v777704 (z.step a)) x') := by
    rw [w447700 z x, w447700 z x', ← integral_add (w527455 z x) (w527455 z x')]
    simp only [split]
  rw [w776518]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := w852331 int (integrable_zero ..) (.of_forall fun a => w677269 h _) (by simp [e])
  exact w304750 ae ((w937969 z x a).add (w937969 z x' a))
    tendsto_const_nhds

private theorem w090872 (x x' : w560912 L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    w530770 (v777704 S) x + w530770 (v777704 S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := w164374 S x
  have w318804 := (w164374 S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add w318804).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int w318804, w881173, w881173,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem w946192 (h : w880964 x x') (S : L) {a : ℝ} (ha : x.v008408 {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← w919496.w391512, ← inf_inf_distrib_left, (w297291 h ha).inf_eq_bot, inf_bot_eq, w694147.val_bot, add_zero]

theorem w032580 (h : w880964 x x') (S : L) :
    w911999 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := w090872 x x' S
  refine ⟨fun k a => ?_, fun k => (w677269 h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [w419733 x] with b hb
    rw [← w946192 h S hb]
    exact sub_nonpos.2 (w472769 (sup_le inf_le_left inf_le_left))
  have ae := w852331 int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine w432727 ?_ tendsto_const_nhds ((w351559 S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := w472769 (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem w023243 (h : w880964 x x') (S : L) : w911999 x x' S ↔
    ∀ a, x.v008408 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (w677269 h _).antisymm ?_⟩
  · refine (w919496.w088851 (sup_le inf_le_left inf_le_left) ?_).symm
    rw [w946192 h S ha]
    exact (w032580 h S).1 k a
  · rw [(w090872 x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [w419733 x] with a ha
    rw [← w946192 h S ha, ← k a ha, sub_self]
    rfl

theorem w953082 (h : w880964 x x') {S T : L} (hS : w911999 x x' S) (hT : w911999 x x' T) :
    w911999 x x' (S ⊔ T) ∧ w911999 x x' (S ⊓ T) := by
  have h₁ := w057316 x S T
  have h₂ := w057316 x' S T
  have h₃ := w677269 h (v777704 (S ⊔ T))
  have h₄ := w677269 h (v777704 (S ⊓ T))
  simp only [w911999] at *
  constructor <;> linarith

theorem w426676 (h : w880964 x x') : w911999 x x' ⊥ ∧ w911999 x x' ⊤ ∧
    SupClosed {S | w911999 x x' S} ∧ InfClosed {S | w911999 x x' S} ∧
    w919496.v510590 {S | w911999 x x' S} ⊆ {S | w911999 x x' S} := by
  refine ⟨by simp [w911999, w390320], by simp [w911999, w259590, w182818 h],
    fun _ hS _ hT => (w953082 h hS hT).1, fun _ hS _ hT => (w953082 h hS hT).2, fun S hS => ?_⟩
  refine (w064423 x x').closure_subset (a := v777704 S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨v777704 T, hT, by rwa [w601784, Real.sqrt_lt' hε]⟩

private theorem w655070 (h : w880964 x x') {S A B : L} (hS : w911999 x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (w472769 (inf_le_inf_left S hA)) _)
  refine w432727 (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((w351559 S x t).add_const _)
  exact ((w032580 h S).1 hS c).trans (add_le_add_right (w472769 (inf_le_inf_left S (hB c hc))) _)

theorem w718488 (h : w880964 x x') (φ : ℝ → ℝ) (hφ : w143928 φ) (hφ' : w143928 fun a => -φ (-a))
    {S : L} (hS : w911999 x x' S) : w911999 (w560912.comp φ hφ x) (w560912.comp _ hφ' x') S := by
  refine (w032580 (w438148 h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (w560912.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (w560912.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (w919790 _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (w560912.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (w919790 _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact w655070 h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact w655070 ((w661912 _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end w357961.w560912.w047084
