module

public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace w925553
open w919496
variable {L : Type*} [w694147 L]

structure w726447 (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  w873438 : ∀ T c, (∀ ε > 0, ∃ S ∈ P, v560712 S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def w426577 (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def w010004 (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem w426577.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ}
    (h : a < a') {S S' : L}
    (hS : w426577 P d a S) (hS' : w426577 P d a' S') : S' ≤ S := by
  have h1 := hS.2 _ (P.sup_mem hS.1 hS'.1)
  have h2 := hS'.2 _ (P.inf_mem hS.1 hS'.1)
  rw [show val (S ⊔ S') = val S + val S' - val (S ⊓ S') by linarith [w919496.w391512 S S']] at h1
  have key : (a' - a) * val S' ≤ (a' - a) * val (S ⊓ S') := by linarith [sup S hS.1 S' hS'.1]
  exact w919496.w088851 inf_le_right (le_of_mul_le_mul_left key (sub_pos.2 h)) ▸
    inf_le_left

private theorem w901192 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  linarith [h n, (div_lt_iff₀ (not_le.1 hx)).1 hn]

namespace w726447
variable (hd : w726447 P d)
include hd

theorem w005579 {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => v560712 (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.w873438 T c fun ε hε => ?_
  have h1 := lim.eventually (gt_mem_nhds hε)
  have h2 := hu.eventually (lt_mem_nhds (show c - ε < c by linarith))
  obtain ⟨i, hi, w645714, h2i⟩ := (hS.and (h1.and h2)).exists
  exact ⟨S i, hi.1, w645714, h2i.trans_le hi.2⟩

theorem v095873 (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * v296260 L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  show d S - a * val S ≤ _
  nlinarith [hC S hS, neg_le_abs a, abs_nonneg a, w694147.w919790 S, w694147.w021539 S]

private theorem v317631 (a : ℝ) : ((fun S => d S - a * val S) '' (P : Set L)).Nonempty :=
  ⟨_, ⊥, hd.bot_mem, rfl⟩

theorem w283286 (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ w010004 P d a :=
  le_csSup (hd.v095873 a) ⟨S, hS, rfl⟩

private theorem w743255 {a : ℝ} {S : L} (hS : w426577 P d a S) :
    w010004 P d a ≤ d S - a * val S :=
  csSup_le (v317631 hd a) (by rintro _ ⟨U, hU, rfl⟩; exact hS.2 U hU)

theorem w409602 (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ P, w010004 P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (v317631 hd a) (show w010004 P d a - ε < w010004 P d a by linarith)
  exact ⟨S, hS, h⟩

theorem w153891 : Antitone (w010004 P d) := fun a b hab ↦
  csSup_le (v317631 hd b) <| by
    rintro _ ⟨S, hS, rfl⟩
    show d S - b * val S ≤ _
    linarith [hd.w283286 a hS, mul_le_mul_of_nonneg_right hab (w694147.w919790 S)]

theorem w678573 {a r : ℝ} (h : HasDerivAt (w010004 P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, w010004 P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def (half_pos hη))
  have ht : 0 < δ / 2 := half_pos hδ
  have e1 := hball (y := δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith)
  have e2 := hball (y := -(δ / 2)) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos ht]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos ht] at e1 e2
  refine ⟨η / 2 * (δ / 2), by positivity, fun S hS hSn => abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [hd.w283286 (a + δ / 2) hS, hd.w283286 (a + -(δ / 2)) hS, (abs_le.1 e1).2,
      (abs_le.1 e2).2]

theorem w615554 {a : ℝ} (h : DifferentiableAt ℝ (w010004 P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, w010004 P d a - ε < d S - a * val S →
      w010004 P d a - ε < d T - a * val T → v560712 S T < η := by
  obtain ⟨ε, hε, w573381⟩ := hd.w678573 (a := a) (r := -deriv (w010004 P d) a)
    (by simpa using h.hasDerivAt) (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT hSn w536135 => ?_⟩
  have hu := P.sup_mem hS hT
  have hi := P.inf_mem hS hT
  have hm : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by
    rw [← mul_add, ← mul_add, w919496.w391512]
  have w654060 := abs_le.1 (w573381 _ hu (by linarith [hd.w283286 a hi, hd.sup S hS T hT]))
  have w554971 := abs_le.1 (w573381 _ hi (by linarith [hd.w283286 a hu, hd.sup S hS T hT]))
  show val (S ⊔ T) - val (S ⊓ T) < η
  linarith [w654060.1, w654060.2, w554971.1, w554971.2]

theorem w155067 {a : ℝ} (h : DifferentiableAt ℝ (w010004 P d) a) : ∃ S, w426577 P d a S := by
  have hex : ∀ n : ℕ, ∃ S ∈ P, w010004 P d a - 1 / ((n : ℝ) + 1) < d S - a * val S :=
    fun n => hd.w409602 a (by positivity)
  choose S hSP hSn using hex
  have hc : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, v560712 (S m) (S n) < ε := by
    intro η hη
    obtain ⟨ε, hε, w752278⟩ := hd.w615554 h hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun m hm n hn => w752278 _ (hSP m) _ (hSP n) ?_ ?_⟩
    · linarith [hSn m, Nat.one_div_le_one_div (α := ℝ) hm]
    · linarith [hSn n, Nat.one_div_le_one_div (α := ℝ) hn]
  obtain ⟨T, hT⟩ := w919496.w645728 S hc
  have w107972 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => w919496.w318761 (S n) T) hT)
  obtain ⟨w246785, w416322⟩ := hd.w005579 (.of_forall fun n => ⟨hSP n, by linarith [hSn n]⟩) hT
    (((tendsto_const_nhds (x := w010004 P d a)).sub tendsto_one_div_add_atTop_nhds_zero_nat).add
      (w107972.const_mul a))
  exact ⟨T, w246785, fun U hU => by linarith [hd.w283286 a hU]⟩

theorem w022074 : Dense {a | ∃ S, w426577 P d a S} := by
  have hmono : Monotone fun a => -w010004 P d a := fun a b hab => neg_le_neg (hd.w153891 hab)
  refine Dense.mono ?_ (Measure.dense_of_ae (μ := volume) hmono.ae_differentiableAt)
  exact fun a ha => hd.w155067 (by simpa using ha.neg)

theorem w228131 {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, w426577 P d b (m b))
    (a : ℝ) : w426577 P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have w713276 : Nonempty {b // b ∈ G ∩ Iio a} := by
    obtain ⟨b, hb, hb'⟩ := hG.exists_between (show a - 1 < a by linarith)
    exact ⟨⟨b, hb, hb'.2⟩⟩
  have hanti : Antitone fun i : {b // b ∈ G ∩ Iio a} => m i.1 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    exacts [w426577.le hd.sup (show (i : ℝ) < j from hlt) (hm _ i.2.1) (hm _ j.2.1), le_rfl]
  rw [iInf_subtype']
  have hcoe : Tendsto (fun i : {b // b ∈ G ∩ Iio a} => (i : ℝ)) atTop (𝓝 a) := by
    refine tendsto_order.2
      ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun i => i.2.2.trans hx⟩
    obtain ⟨b, hb, hb'⟩ := hG.exists_between hx
    exact (eventually_ge_atTop (⟨b, hb, hb'.2⟩ : {b // b ∈ G ∩ Iio a})).mono
      fun i hi => hb'.1.trans_le (Subtype.coe_le_coe.2 hi)
  have w107972 := w694147.w630051 hanti
  have w110546 : Tendsto (fun i : {b // b ∈ G ∩ Iio a} =>
      v560712 (m i.1) (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) atTop (𝓝 0) :=
    (sub_self (val (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) ▸ w107972.sub_const _).congr
    fun i => by rw [w919496.w640794, w919496.w217093 (iInf_le _ i)]
  obtain ⟨w246785, w416322⟩ := hd.w005579 (.of_forall fun i => ⟨(hm _ i.2.1).1, by
    linarith [w743255 hd (hm _ i.2.1), hd.w153891 (le_of_lt i.2.2)]⟩) w110546
    ((tendsto_const_nhds (x := w010004 P d a)).add (hcoe.mul w107972))
  exact ⟨w246785, fun U hU => by linarith [hd.w283286 a hU]⟩

theorem v480167 : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧
    ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧ ∀ a, w426577 P d a (s a) := by
  have hG := hd.w022074
  have hex : ∀ b ∈ {a | ∃ S, w426577 P d a S}, ∃ S, w426577 P d b S := fun b hb => hb
  choose! m hm using hex
  obtain ⟨s, hs⟩ : ∃ s : ℝ → L, ∀ a, s a = ⨅ b ∈ {a | ∃ S, w426577 P d a S} ∩ Iio a, m b :=
    ⟨_, fun _ => rfl⟩
  have hmax : ∀ a, w426577 P d a (s a) := fun a => by rw [hs]; exact hd.w228131 hG hm a
  have hanti : Antitone s := by
    intro a a' h
    rw [hs, hs]
    exact le_iInf₂ fun b hb => iInf₂_le b ⟨hb.1, hb.2.trans_le h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨s, hanti, fun a => le_antisymm (le_iInf₂ fun b hb => hanti (le_of_lt hb)) ?_, ?_, ?_,
    hmax⟩
  · conv_rhs => rw [hs a]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    calc ⨅ b ∈ Iio a, s b ≤ s b := iInf₂_le b hba
      _ ≤ m c := by rw [hs b]; exact iInf₂_le c ⟨hc.1, hcb⟩
  · apply w694147.w614521
    show val (⊤ : L) ≤ _
    refine sub_nonpos.1 (w901192 (C := C - d ⊤) fun n => ?_)
    have h4 := mul_le_mul_of_nonneg_left (w919496.w472769 (le_iSup s (-(n : ℝ)))) n.cast_nonneg
    linarith [(hmax (-n)).2 ⊤ hd.top_mem, hC _ (hmax (-n)).1]
  · apply w694147.w974805
    refine w901192 (C := C) fun n => ?_
    have h1 := (hmax n).2 ⊥ hd.bot_mem
    rw [hd.bot, w694147.val_bot] at h1
    have h4 := mul_le_mul_of_nonneg_left (w919496.w472769 (iInf_le s (n : ℝ))) n.cast_nonneg
    linarith [hC _ (hmax n).1]

end w726447
end w925553
end w357961
