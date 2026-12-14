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

theorem w426577.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ} (h : a < a') {S S' : L}
    (hS : w426577 P d a S) (hS' : w426577 P d a' S') : S' ≤ S := by
  have h₁ := hS.2 _ (P.sup_mem hS'.1 hS.1)
  have h₂ := hS'.2 _ (P.inf_mem hS'.1 hS.1)
  have h₃ := sup _ hS'.1 _ hS.1
  have h₄ : val (S' ⊔ S) = val S' + val S - val (S' ⊓ S) := by linarith [w391512 S' S]
  rw [h₄] at h₁
  refine w427529 (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  rw [rel]
  linarith

private theorem w900554 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  exact (h n).not_gt ((div_lt_iff₀ pos).1 hn)

namespace w726447
variable (hd : w726447 P d)
include hd

theorem w005579 {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => v560712 (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.w873438 T c fun ε hε => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ :=
    (hS.and ((lim.eventually_lt_const hε).and (hu.eventually_const_lt (sub_lt_self c hε)))).exists
  exact ⟨S i, h₁.1, h₂, h₃.trans_le h₁.2⟩

theorem v095873 (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * v296260 L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h₁ : -a * val S ≤ |a| * val S := mul_le_mul_of_nonneg_right (neg_le_abs a) (w694147.w919790 S)
  have h₂ := mul_le_mul_of_nonneg_left (w694147.w021539 S) (abs_nonneg a)
  have h₃ := hC S hS
  dsimp only
  linarith

theorem w283286 (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ w010004 P d a :=
  le_csSup (hd.v095873 a) ⟨S, hS, rfl⟩

theorem w409602 (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ P, w010004 P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_lt_csSup (s := (fun S => d S - a * val S) '' P)
    ⟨_, ⊥, hd.bot_mem, rfl⟩ (sub_lt_self (w010004 P d a) hε)
  exact ⟨S, hS, h⟩

theorem w153891 : Antitone (w010004 P d) := fun a b h =>
  csSup_le ⟨_, ⊥, hd.bot_mem, rfl⟩ <| by
    rintro _ ⟨S, hS, rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (w694147.w919790 S)) _).trans (hd.w283286 a hS)

theorem w678573 {a r : ℝ} (h : HasDerivAt (w010004 P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, w010004 P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  have small := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hη)
  obtain ⟨t₂, ht₂, ht⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨t, pos, lt⟩ : ∃ t > 0, t < t₂ := ⟨t₂ / 2, half_pos ht₂, half_lt_self ht₂⟩
  have up := ht (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos pos])
  have down := ht (y := -t) (by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos pos])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at up down
  rw [abs_of_pos pos] at up
  rw [abs_neg t, abs_of_pos pos] at down
  refine ⟨η / 2 * t, by positivity, fun S hS w305471 => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd.w283286 (a + t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (w010004 P d (a + t) - w010004 P d a - t * -r)]
  · have := hd.w283286 (a + -t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (w010004 P d (a + -t) - w010004 P d a - -t * -r)]

theorem w615554 {a : ℝ} (h : DifferentiableAt ℝ (w010004 P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, w010004 P d a - ε < d S - a * val S → w010004 P d a - ε < d T - a * val T →
      v560712 S T < η := by
  obtain ⟨ε, hε, w305471⟩ := hd.w678573 (a := a) (r := -deriv (w010004 P d) a) (by simpa using h.hasDerivAt)
    (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT h₁ h₂ => ?_⟩
  have h₃ := hd.sup S hS T hT
  have h₄ : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by rw [← mul_add, w391512, mul_add]
  have h₅ := hd.w283286 a (P.sup_mem hS hT)
  have h₆ := hd.w283286 a (P.inf_mem hS hT)
  have h₇ := abs_le.1 (w305471 _ (P.sup_mem hS hT) (by linarith))
  have h₈ := abs_le.1 (w305471 _ (P.inf_mem hS hT) (by linarith))
  rw [v560712]
  linarith [h₇.2, h₈.1]

theorem w155067 {a : ℝ} (h : DifferentiableAt ℝ (w010004 P d) a) : ∃ S, w426577 P d a S := by
  choose S hS w305471 using fun n : ℕ => hd.w409602 a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have w285976 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨T, hT⟩ := w645728 S fun η hη => by
    obtain ⟨ε, hε, close⟩ := hd.w615554 h hη
    obtain ⟨k, hk⟩ := eventually_atTop.1 (w285976.eventually_lt_const hε)
    exact ⟨k, fun m hm n hn => close _ (hS m) _ (hS n) (by linarith [w305471 m, hk m hm])
      (by linarith [w305471 n, hk n hn])⟩
  have w615962 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => w318761 _ _) hT)
  have := hd.w005579 (u := fun n : ℕ => w010004 P d a - 1 / (n + 1) + a * val (S n))
    (.of_forall fun n => ⟨hS n, by linarith [w305471 n]⟩) hT ((w285976.const_sub _).add (w615962.const_mul a))
  exact ⟨T, this.1, fun U hU => by linarith [hd.w283286 a hU, this.2]⟩

theorem w022074 : Dense {a | ∃ S, w426577 P d a S} := by
  refine (Measure.dense_of_ae (μ := volume) ?_)
  filter_upwards [hd.w153891.neg.ae_differentiableAt] with a ha
  exact hd.w155067 (differentiableAt_neg_iff.1 ha)

theorem w228131 {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, w426577 P d b (m b)) (a : ℝ) :
    w426577 P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have anti : ∀ b ∈ G, ∀ c ∈ G, b ≤ c → m c ≤ m b := fun b hb c hc h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hm b hb).le hd.sup l (hm c hc)
  have ne : (𝓝[G ∩ Iio a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal ?_ isClosed_closure
      (show a ∈ closure (Iio a) by simp))
    rw [inter_comm]
    exact hG.open_subset_closure_inter isOpen_Iio
  have : Nonempty (G ∩ Iio a :) := (ne.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  have dir : Directed (· ≥ ·) fun b : (G ∩ Iio a :) => m b := fun b c =>
    ⟨max b c, anti _ b.2.1 _ (max b c).2.1 (le_max_left b c), anti _ c.2.1 _ (max b c).2.1 (le_max_right b c)⟩
  have w700060 := w694147.w213685 dir
  rw [iInf_subtype''] at w700060
  generalize hT : ⨅ b ∈ G ∩ Iio a, m b = T at w700060 ⊢
  have le : ∀ b ∈ G ∩ Iio a, T ≤ m b := fun b hb => hT ▸ iInf₂_le b hb
  have w615962 : Tendsto (fun b => val (m b)) (𝓝[G ∩ Iio a] a) (𝓝 (val T)) := by
    refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b hb =>
      hc.trans_le (w472769 (le b hb)), fun c hc => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := w700060.exists_between hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b.2.2)] with b' h₁ h₂
    exact (w472769 (anti _ b.2.1 _ h₁.1 (le_of_lt h₂))).trans_lt hb
  have w191478 : Tendsto (fun b => v560712 (m b) T) (𝓝[G ∩ Iio a] a) (𝓝 0) := by
    refine (sub_self (val T) ▸ w615962.sub_const (val T)).congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
    exact (w217093 (le b hb)).symm.trans (w640794 _ _)
  have w170789 : Tendsto (fun b => b) (𝓝[G ∩ Iio a] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ S ∈ P, T ∈ P ∧ d S - a * val S + a * val T ≤ d T := fun S hS =>
    hd.w005579 (u := fun b => d S - b * val S + b * val (m b))
      (eventually_nhdsWithin_of_forall fun b hb => ⟨(hm b hb.1).1, by linarith [(hm b hb.1).2 S hS]⟩) w191478
      (((w170789.mul_const _).const_sub _).add (w170789.mul w615962))
  exact ⟨(key ⊥ hd.bot_mem).1, fun S hS => by linarith [(key S hS).2]⟩

theorem v480167 : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧ ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧
    ∀ a, w426577 P d a (s a) := by
  have hG := hd.w022074
  generalize hG' : {a | ∃ S, w426577 P d a S} = G at hG
  have ex : ∀ a ∈ G, ∃ S, w426577 P d a S := fun a ha => by rwa [← hG'] at ha
  choose! m hm using ex
  have max := hd.w228131 hG hm
  have anti : Antitone fun a => ⨅ b ∈ G ∩ Iio a, m b := fun a a' h =>
    biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨_, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun c hc => ?_),
    w694147.w614521 ?_, w694147.w974805 ?_, max⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between (show c < a from hc.2)
    exact iInf₂_le_of_le b hba (iInf₂_le c ⟨hc.1, hcb⟩)
  · refine sub_nonpos.1 (w900554 (C := C - d ⊤) fun n => ?_)
    have h₁ := (max (-n)).2 ⊤ hd.top_mem
    have h₂ := mul_le_mul_of_nonneg_left (w472769 (le_iSup (fun a => ⨅ b ∈ G ∩ Iio a, m b) (-n))) n.cast_nonneg
    rw [v296260]
    linarith [hC _ (max (-n)).1]
  · refine w900554 (C := C) fun n => ?_
    have h₁ := (max n).2 ⊥ hd.bot_mem
    have h₂ := mul_le_mul_of_nonneg_left (w472769 (iInf_le (fun a => ⨅ b ∈ G ∩ Iio a, m b) n)) n.cast_nonneg
    rw [hd.bot, w694147.val_bot] at h₁
    linarith [hC _ (max n).1]

end w726447
end w925553
end w357961
