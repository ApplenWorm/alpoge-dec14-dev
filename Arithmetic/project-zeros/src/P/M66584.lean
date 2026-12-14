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
  set d : ℝ → ℝ := fun a => w530770 (v777704 (z.step a)) x + w530770 (v777704 (z.step a)) x'
  have e : (fun a => w530770 (v777704 (z.step a)) x - (if a ≤ 0 then x.v463997 else 0)) +
      (fun a => w530770 (v777704 (z.step a)) x' - if a ≤ 0 then x'.v463997 else 0) =ᵐ[volume] d :=
    ae_of_all _ fun a => by simp only [Pi.add_apply, d, w182818 h]; split_ifs <;> ring
  have hi : Integrable d := ((w527455 z x).add (w527455 z x')).congr e
  have he : w530770 z x + w530770 z x' = ∫ a, d a := by
    rw [w447700 z x, w447700 z x',
      ← integral_add (w527455 z x) (w527455 z x')]
    exact integral_congr_ae e
  rw [he]
  constructor
  · intro hk
    rw [show d = fun _ => 0 from funext hk, integral_zero]
  · intro h0 a
    exact w304750 (w852331 hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a => w677269 h _) (by simp [h0]))
      ((w937969 z x a).add (w937969 z x' a)) tendsto_const_nhds

private theorem w090872 (x x' : w560912 L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    w530770 (v777704 S) x + w530770 (v777704 S) x' =
      ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have h1 := w164374 S x
  have h2 : Integrable fun a => val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0 :=
    (w164374 S x').comp_neg
  have hae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    rcases (show a ≠ 0 from ha).lt_or_gt with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [w881173 S x, w881173 S x',
    ← integral_neg_eq_self (fun b => val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem w946192 (h : w880964 x x') (S : L) {a : ℝ} (ha : x.v008408 {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  have hdis : S ⊓ x.step a ⊓ (S ⊓ x'.step (-a)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (w297291 h ha).inf_eq_bot.le)
  have := w919496.w391512 (S ⊓ x.step a) (S ⊓ x'.step (-a))
  rw [hdis, w694147.val_bot] at this
  linarith

theorem w032580 (h : w880964 x x') (S : L) :
    w911999 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := w090872 x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [w419733 x] with a ha
    linarith [w946192 h S ha, w919496.strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold w911999
  rw [he]
  constructor
  · intro h0 a
    have hae := w852331 hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])
    refine w432727 (a := a) (f := fun _ => val S)
      (g := fun b => val (S ⊓ x.step b) + val (S ⊓ x'.step (-a))) ?_ tendsto_const_nhds
      ((w351559 S x a).add tendsto_const_nhds)
    filter_upwards [hae] with b (hb : _ = (0 : ℝ)) hba
    have := w919496.strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))
    linarith
  · intro w573381
    exact integral_eq_zero_of_ae (hle.mono fun a ha => le_antisymm ha (sub_nonneg.2 (w573381 a)))

theorem w023243 (h : w880964 x x') (S : L) : w911999 x x' S ↔
    ∀ a, x.v008408 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  constructor
  · intro hS a ha
    have w573381 := (w032580 h S).1 hS a
    rw [← w946192 h S ha] at w573381
    exact (eq_of_le_of_not_lt (sup_le inf_le_left inf_le_left) fun hlt =>
      (w919496.strict hlt).not_ge w573381).symm
  · intro hS
    refine ((w090872 x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
    filter_upwards [w419733 x] with a ha
    rw [← w946192 h S ha, ← hS a ha, sub_self]; rfl

theorem w953082 (h : w880964 x x') {S T : L} (hS : w911999 x x' S)
    (hT : w911999 x x' T) : w911999 x x' (S ⊔ T) ∧ w911999 x x' (S ⊓ T) := by
  have h1 := w057316 x S T
  have h2 := w057316 x' S T
  have h3 := w677269 h (v777704 (S ⊔ T))
  have h4 := w677269 h (v777704 (S ⊓ T))
  unfold w911999 at *
  constructor <;> linarith

theorem w426676 (h : w880964 x x') : w911999 x x' ⊥ ∧ w911999 x x' ⊤ ∧
    SupClosed {S | w911999 x x' S} ∧ InfClosed {S | w911999 x x' S} ∧
    w919496.v510590 {S | w911999 x x' S} ⊆ {S | w911999 x x' S} := by
  refine ⟨(w023243 h ⊥).2 fun a _ => by simp,
    (w023243 h ⊤).2 fun a ha => by rw [top_inf_eq, top_inf_eq, (w297291 h ha).sup_eq_top],
    fun S hS T hT => (w953082 h hS hT).1, fun S hS T hT => (w953082 h hS hT).2,
    fun S hS => ?_⟩
  change ∀ ε > 0, ∃ b ∈ {S | w911999 x x' S}, w919496.v560712 S b < ε at hS
  show w530770 (v777704 S) x + w530770 (v777704 S) x' = 0
  have key : ∀ ε ∈ Ioi (0 : ℝ), |w530770 (v777704 S) x + w530770 (v777704 S) x'| ≤ (w225675 x + w225675 x') * √ε := by
    intro ε hε
    obtain ⟨T, hT, hd⟩ := hS ε hε
    have hT : w530770 (v777704 T) x + w530770 (v777704 T) x' = 0 := hT
    have hs := Real.sqrt_le_sqrt hd.le
    have := mul_le_mul_of_nonneg_left hs (w603083 x)
    have := mul_le_mul_of_nonneg_left hs (w603083 x')
    obtain ⟨a1, a2⟩ := abs_le.1 (w335166 S T x)
    obtain ⟨w747348, w583709⟩ := abs_le.1 (w335166 S T x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const.mul Real.continuous_sqrt).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key))

theorem w718488 (h : w880964 x x') (φ : ℝ → ℝ) (hφ : w143928 φ) (hφ' : w143928 fun a => -φ (-a))
    {S : L} (hS : w911999 x x' S) : w911999 (w560912.comp φ hφ x) (w560912.comp _ hφ' x') S := by
  rw [w032580 (w438148 h φ hφ hφ')]
  intro a
  have key : ∀ A B : L, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases w264725 : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b => hA b (w264725 b))))]
      linarith [w919790 (S ⊓ B)]
    by_cases hnone : ∀ b, φ b < a
    · rw [inf_eq_left.2 (show S ≤ B from le_top.trans (x'.top.ge.trans
        (iSup_le fun b => by simpa using hB (-b) (hnone (-b)).le)))]
      linarith [w919790 (S ⊓ A)]
    push Not at w264725 hnone
    obtain ⟨w277002, w055743⟩ := w264725
    obtain ⟨w747348, hb1⟩ := hnone
    have hbdd : BddBelow {b | a ≤ φ b} := ⟨w277002, fun t (ht : a ≤ φ t) =>
      not_lt.1 fun hlt => by linarith [hφ.mono hlt.le]⟩
    set t := sInf {b | a ≤ φ b}
    have w573381 := (w032580 h S).1 hS
    by_cases ht : a ≤ φ t
    · refine (w432727 (a := t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ x.step c) + val (S ⊓ B)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds ((w351559 S x t).add tendsto_const_nhds)).trans ?_
      · have hc' : φ c ≤ a := le_of_not_gt fun h' => (csInf_le hbdd (h'.le : a ≤ φ c)).not_gt hc
        linarith [w573381 c, w919496.strict.monotone (inf_le_inf_left S (hB c hc'))]
      · linarith [w919496.strict.monotone (inf_le_inf_left S (hA _ ht))]
    · refine (w432727 (a := -t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ A) + val (S ⊓ x'.step c)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds (tendsto_const_nhds.add (w351559 S x' (-t)))).trans ?_
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt ⟨w747348, hb1⟩ (show t < -c by linarith)
        have := w573381 (-c)
        rw [neg_neg] at this
        linarith [w919496.strict.monotone (inf_le_inf_left S (hA _ (ht'.trans (hφ.mono htc.le))))]
      · linarith [w919496.strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
  rw [w900059, w900059]
  refine key _ _ (fun b hb => le_iSup₂_of_le b hb le_rfl)
    (fun c hc => le_iSup₂_of_le (-c) (by simpa using hc) le_rfl)

end w357961.w560912.w047084
