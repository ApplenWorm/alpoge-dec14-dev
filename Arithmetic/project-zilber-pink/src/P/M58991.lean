module
public import P.M91773
import P.M88024

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w421636
namespace v556251
variable (T : v556251) {ι κ : Type} [Fintype ι] [Fintype κ]

def w605439 (S : T.tov747052.Sub ι) (n : T.tov747052.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S

def v992012 (n : T.tov747052.Sub Unit) (φ : ℝ) : Prop := T.w857491 φ T.o ≤ n ∧ n ≤ T.w857491 (-φ) T.o

variable {T} {S S' : T.tov747052.Sub ι} {n n' : T.tov747052.Sub Unit}

theorem w615362 (hS : T.v229830 S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S := fun _ _ h =>
  w800380 (inf_le_inf_left _ (w884251 (neg_le_neg h) hS.1)) (w935052 hS hn _)
    (w528258 hS inf_le_right)

theorem w118141 (hS : T.v229830 S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S) atTop (𝓝 (T.w605439 S n)) := by
  have mono := w615362 hS hn
  have h := tendsto_atTop_ciSup mono ⟨_, Set.forall_mem_range.2 fun φ =>
    (mono (le_max_left φ 0)).trans (w079056 hS hn (le_max_right φ 0))⟩
  rwa [w605439, h.limUnder_eq]

private theorem w875154 (hS : T.v229830 S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.v857391 S - (T.rel (T.w857491 (-φ) S) (n.pow ι)).toReal) atTop
      (𝓝 (T.w605439 S n)) :=
  (w118141 hS hn).congr fun φ => w103901 hS hn φ

theorem w388845 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.w857491 (-φ) S ∈ T.L ι ∧ T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S =
      T.tow738040.w907786 (n.pow ι) - T.tow738040.w907786 (n.pow ι ⊔ T.w857491 (-φ) S) + φ * T.v857391 S := by
  have hN := w112326 (ι := ι) hn
  have mem : n.pow ι ⊔ T.w857491 (-φ) S ∈ T.L ι :=
    (w440715 ((T.C ι).sup_mem (T.w455080 ι hN) (T.w647272 _ S hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ hN).2 (T.tow924590.w895721 _ le_sup_left))
  have e := w629995 mem hN
  rw [w012649 le_sup_left, T.tow924590.w190774] at e
  exact ⟨mem, by rw [w103901 hS hn]; linarith⟩

theorem w519197 (hS : T.v229830 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.w857491 (-φ) T.o) :
    T.w605439 S n = T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S :=
  tendsto_nhds_unique (w118141 hS hn) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop φ).mono fun _ hψ => (congrArg (T.v498322 · S) (w705388 hS h hψ)).symm))

theorem w677473 (hS : T.v229830 S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.tov747052.Sub ι}
    (h₁ : X ≤ n.pow ι) (h₂ : X ≤ T.w857491 (-φ) S) (hX : T.rel S X ≠ ∞) : T.v498322 X S ≤ T.w605439 S n :=
  (w800380 (le_inf h₁ h₂) hX (w528258 hS inf_le_right)).trans
    ((w615362 hS hn).ge_of_tendsto (w118141 hS hn) φ)

theorem w362334 (hS : T.v229830 S) : T.w605439 S T.o = 0 := by
  rw [w519197 hS w691356 (φ := 0) (le_of_eq (by rw [neg_zero, w033000 (T.w455080 _ w691356)])),
    neg_zero, w033000 hS.1, inf_eq_right.2 hS.2.1, w131284]

theorem w753899 (hn : n ∈ T.L Unit) : T.w605439 (⊥ : T.tov747052.Sub ι) n = 0 :=
  tendsto_nhds_unique (w118141 w762388.1 hn)
    (tendsto_const_nhds.congr fun φ => by rw [w831405, inf_bot_eq, w131284])

theorem w034898 (hn : n ∈ T.L Unit) :
    T.w605439 (T.o.pow ι) n = Fintype.card ι * T.tow738040.w907786 n := by
  have hN := w112326 (ι := ι) hn
  have hO := w891229 (T := T) (ι := ι)
  have e : T.tow738040.w907786 (n.pow ι) = Fintype.card ι * T.tow738040.w907786 n := by
    simp only [w738040.w907786, T.tow924590.w961527, w972527, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    ring
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN)
    (fun _ => zero_le) fun _ => le_self_add
  have t0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).const_sub
    (T.tow738040.w907786 (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero, e] at t0
  refine tendsto_nhds_unique (w118141 hO.1 hn) (t0.congr fun φ => ?_)
  obtain ⟨mem, h⟩ := w388845 hO.1 hn φ
  have e2 := w629995 mem (w366062 (-φ) (T.w217317 ι))
  rw [w012649 le_sup_right, T.tow924590.w899563, w823448 _ (T.w217317 ι), w738040.w464316] at e2
  rw [h, hO.2, Function.comp_apply]
  linarith

theorem w933950 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.w605439 S (T.w857491 (-ϑ) n) = T.w605439 S n + ϑ * T.v857391 S := by
  refine tendsto_nhds_unique (w875154 hS (w366062 _ hn)) ((((w875154 hS hn).comp
    (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.v857391 S)).congr fun φ => ?_)
  rw [Function.comp_apply, id, ← w943659 _ (T.w455080 _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring,
    w571527 _ _ hS.1, w530617 _ (T.w647272 _ _ hS.1) (v027533 (T.w455080 _ hn))]
  ring

theorem w375942 {S' : T.tov747052.Sub κ} (hS : T.v229830 S) (hS' : T.v229830 S') (hn : n ∈ T.L Unit) :
    T.w605439 (S.w530411 S') n = T.w605439 S n + T.w605439 S' n :=
  tendsto_nhds_unique (w875154 (hS.w530411 hS').1 hn)
    (((w875154 hS hn).add (w875154 hS' hn)).congr fun φ => by
      rw [(hS.w530411 hS').2, w309448 _ hS.1 hS'.1, v747052.Sub.w016701, T.tow924590.w004905,
        ENNReal.toReal_add (w938445 hS hn _) (w938445 hS' hn _)]
      ring)

theorem w674723 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.w605439 S n - T.w605439 S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((w875154 hS hn).sub (w875154 hS hn')) fun φ => ?_
  have ha := w938445 hS hn (-φ)
  have hb := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι))
    (w421636.w306537 (T.w455080 _ hn) hn')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩)
    (T.tow924590.w961527 ι n n' ▸ T.tow924590.w668624 (T.w857491 (-φ) S) (n.pow ι) (n'.pow ι))
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem w447706 (hS : T.v229830 S) (hS' : T.v229830 S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.v992012 n φ) : |T.w605439 S' n - T.w605439 S n| ≤ φ * (T.v857391 S' - T.v857391 S) := by
  have hφ := w488782 (hb.1.trans hb.2)
  have hr := w325898 hS' h
  have ha := w938445 hS hn (-φ)
  rw [w519197 hS hn hb.2, w519197 hS' hn hb.2, w103901 hS hn, w103901 hS' hn]
  have up := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ha⟩)
    (w947206 hS hS' h hφ hb.1)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg two_pos.le hφ) (sub_nonneg.2 hr))] at up
  have lo := ENNReal.toReal_mono (w938445 hS' hn _)
    (T.tow924590.w473026 ((w369498 (-φ) hS.1 hS'.1).2 h) (n.pow ι))
  rw [abs_le]
  constructor <;> linarith

theorem w772769 {S'' : T.tov747052.Sub ι} (hS : T.v229830 S) (hS' : T.v229830 S') (hS'' : T.v229830 S'')
    (h : S ⊔ S' ≤ S'') (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.w605439 S n + T.w605439 S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.w605439 S'' n + T.w605439 (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((w875154 hS hn).add (w875154 hS' hn)).sub_const _)
    ((w875154 hS'' hn).add (w875154 (hS.v467638 hS') hn))
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have sub := T.tow924590.w025143 (T.w857491 (-φ) S) (T.w857491 (-φ) S') (n.pow ι)
  rw [← w268126 _ hS.1 hS'.1, ← w328765 _ hS.1 hS'.1] at sub
  have w881442 := T.tow924590.w668624 (T.w857491 (-φ) S'') (T.w857491 (-φ) (S ⊔ S')) (n.pow ι)
  rw [w530617 _ hS''.1 ((T.C ι).sup_mem hS.1 hS'.1)] at w881442
  have ha := w938445 hS hn (-φ)
  have hb := w938445 hS' hn (-φ)
  have key := calc T.rel (T.w857491 (-φ) S'') (n.pow ι) + T.rel (T.w857491 (-φ) (S ⊓ S')) (n.pow ι)
      _ ≤ T.rel S'' (S ⊔ S') + T.rel (T.w857491 (-φ) (S ⊔ S')) (n.pow ι) +
          T.rel (T.w857491 (-φ) (S ⊓ S')) (n.pow ι) :=
        add_le_add w881442 le_rfl
      _ ≤ T.rel S'' (S ⊔ S') +
          (T.rel (T.w857491 (-φ) S) (n.pow ι) + T.rel (T.w857491 (-φ) S') (n.pow ι)) := by
        rw [add_assoc]
        exact add_le_add le_rfl sub
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.add_ne_top.2 ⟨ha, hb⟩⟩) key
  rw [ENNReal.toReal_add hfin (ENNReal.add_ne_top.2 ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
    ENNReal.toReal_add (w938445 hS'' hn _) (w938445 (hS.v467638 hS') hn _)] at this
  beta_reduce
  nlinarith [w776086 hS hS' hS'' h]

theorem w626198 (t : Matrix κ ι ℤ) {S' : T.tov747052.Sub κ} (hS : T.v229830 S)
    (hK : T.v229830 (S ⊓ v747052.Sub.v663963 t ⊥))
    (hS' : T.v229830 S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.w605439 S n ≤ T.w605439 (S ⊓ v747052.Sub.v663963 t ⊥) n + T.w605439 S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (w875154 hS hn)
    (((w875154 hK hn).add (w875154 hS' hn)).add_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have w385946 := T.tow924590.w258464 t (T.w857491 (-φ) S) (v747052.Sub.w458927 t n)
  rw [← w956639 _ t hS.1, ← w831405 (-φ), ← w333525 _ t hS.1 (T.bot_mem' κ)] at w385946
  have w881442 := T.tow924590.w668624 (T.w857491 (-φ) S') (T.w857491 (-φ) (S.map t)) (n.pow κ)
  rw [w530617 _ hS'.1 (T.w944867 t S hS.1)] at w881442
  have ha := w938445 hS' hn (-φ)
  have hb := w938445 hK hn (-φ)
  have key := calc T.rel (T.w857491 (-φ) S') (n.pow κ) + T.rel (T.w857491 (-φ) (S ⊓ v747052.Sub.v663963 t ⊥)) (n.pow ι)
      _ ≤ T.rel S' (S.map t) + T.rel (T.w857491 (-φ) (S.map t)) (n.pow κ) +
          T.rel (T.w857491 (-φ) (S ⊓ v747052.Sub.v663963 t ⊥)) (n.pow ι) := add_le_add w881442 le_rfl
      _ ≤ T.rel S' (S.map t) + T.rel (T.w857491 (-φ) S) (n.pow ι) := by
        rw [add_assoc]
        exact add_le_add le_rfl w385946
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, w938445 hS hn _⟩) key
  rw [ENNReal.toReal_add hfin (w938445 hS hn _), ENNReal.toReal_add ha hb] at this
  beta_reduce
  nlinarith [w137044 t hS hK hS' h]

theorem w056119 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (hS : T.v229830 S) (hn : n ∈ T.L Unit) : T.w605439 (S.map t) n = T.w605439 S n := by
  unfold w605439
  congr 1
  funext φ
  rw [w956639 _ t hS.1, inf_comm, ← v747052.Sub.w394889, v747052.Sub.w485331 h, v556251.v498322,
    v556251.v498322, T.tow924590.w101176 h, T.tow924590.w101176 h, inf_comm (T.w857491 (-φ) S)]

theorem w921459 (x : T.tow738040.X) : ∃ tr : ℕ → T.tow738040.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.w857491 (-(φ : ℝ)) T.o ⊔ T.w857491 φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨w421636.trunc x, w421636.w107807 x, w421636.w607044 x, w421636.w716128 x⟩

theorem v950857 (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.v992012 n φ) :
    ∃ x : T.tow738040.X, x.pt.1 = n :=
  ⟨w421636.v779970 hn hb.1 hb.2, rfl⟩

theorem w075919 (x x' : T.tow738040.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' :=
  w421636.w075919 x x'

theorem w159966 (x x' : T.tow738040.X) {φ : ℝ} (h : T.v992012 x.pt.1 φ)
    (h' : T.v992012 x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  w421636.w999721 x x' h.1 h.2 h'.1 h'.2

end v556251
end w357961
