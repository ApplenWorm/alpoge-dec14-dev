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
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (w615362 hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (w615362 hS hn (le_max_left φ 0)).trans (w079056 hS hn (le_max_right φ 0))

private theorem w875154 (hS : T.v229830 S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.v857391 S - (T.rel (T.w857491 (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.w605439 S n)) :=
  (w118141 hS hn).congr (w103901 hS hn)

theorem w388845 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.w857491 (-φ) S ∈ T.L ι ∧ T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S =
      T.tow738040.w907786 (n.pow ι) - T.tow738040.w907786 (n.pow ι ⊔ T.w857491 (-φ) S) + φ * T.v857391 S := by
  have hL : n.pow ι ⊔ T.w857491 (-φ) S ∈ T.L ι :=
    (w440715 ((T.C ι).sup_mem (v027533 (T.w455080 _ hn)) (T.w647272 _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (w112326 hn)).2 (T.w895721 _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← w629995 (w112326 hn) hL, w969105 le_sup_left, T.w190774, w103901 hS hn]
  ring

theorem w519197 (hS : T.v229830 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.w857491 (-φ) T.o) :
    T.w605439 S n = T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S :=
  tendsto_nhds_unique (w118141 hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [w705388 hS h hψ]

theorem w677473 (hS : T.v229830 S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.tov747052.Sub ι} (h₁ : X ≤ n.pow ι)
    (h₂ : X ≤ T.w857491 (-φ) S) (hX : T.rel S X ≠ ∞) : T.v498322 X S ≤ T.w605439 S n :=
  (w800380 (le_inf h₁ h₂) hX (w528258 hS inf_le_right)).trans
    ((w615362 hS hn).ge_of_tendsto (w118141 hS hn) φ)

theorem w362334 (hS : T.v229830 S) : T.w605439 S T.o = 0 := by
  rw [w519197 hS w691356 (φ := 0) (by rw [neg_zero, w033000 (T.w455080 _ w691356)]), neg_zero, w033000 hS.1,
    inf_eq_right.2 hS.2.1, w131284]

theorem w753899 (hn : n ∈ T.L Unit) : T.w605439 (⊥ : T.tov747052.Sub ι) n = 0 :=
  tendsto_nhds_unique (w118141 w762388.1 hn) <| by
    simpa only [w831405, inf_bot_eq, w131284] using tendsto_const_nhds

theorem w034898 (hn : n ∈ T.L Unit) : T.w605439 (T.o.pow ι) n = Fintype.card ι * T.tow738040.w907786 n := by
  have hN : n.pow ι ∈ T.L ι := w112326 hn
  have hvol : T.tow738040.w907786 (n.pow ι) = Fintype.card ι * T.tow738040.w907786 n := by
    simp only [w738040.w907786, T.w961527, ENNReal.toReal_mul, ENNReal.toReal_natCast, v747052.Sub.w972527]
    ring
  have htail : Tendsto (fun φ : ℝ => T.rel (n.pow ι) (T.w857491 (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.tow738040.w907786 (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (w118141 w891229.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have w469651 : n.pow ι ⊓ T.w857491 (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (w366062 _ (T.w217317 ι))
  rw [w629995 w469651 (T.w217317 ι), w738040.w464316, Function.comp, ← T.w961613, ← w012649 inf_le_left,
    w629995 hN w469651]
  ring

theorem w933950 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.w605439 S (T.w857491 (-ϑ) n) = T.w605439 S n + ϑ * T.v857391 S := by
  have h := ((w875154 hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.v857391 S)
  refine tendsto_nhds_unique (w875154 hS (w366062 _ hn)) (h.congr fun φ => ?_)
  rw [← w943659 _ (T.w455080 _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, w571527 _ _ hS.1,
    w530617 _ (T.w647272 _ _ hS.1) (v027533 (T.w455080 _ hn))]
  simp only [Function.comp, id]
  ring

theorem w375942 {S' : T.tov747052.Sub κ} (hS : T.v229830 S) (hS' : T.v229830 S') (hn : n ∈ T.L Unit) :
    T.w605439 (S.w530411 S') n = T.w605439 S n + T.w605439 S' n := by
  refine tendsto_nhds_unique (w875154 (hS.w530411 hS').1 hn)
    (((w875154 hS hn).add (w875154 hS' hn)).congr fun φ => ?_)
  rw [(hS.w530411 hS').2, w309448 _ hS.1 hS'.1, v747052.Sub.w016701, T.w004905,
    ENNReal.toReal_add (w938445 hS hn _) (w938445 hS' hn _)]
  ring

theorem w674723 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.w605439 S n - T.w605439 S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((w875154 hS hn).sub (w875154 hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add' (T.w668624 (T.w857491 (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (w938445 hS hn _))
    (fun e => absurd e (w306537 (v027533 (T.w455080 _ hn)) (w112326 hn')))
  rw [T.w961527, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem w447706 (hS : T.v229830 S) (hS' : T.v229830 S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.v992012 n φ) : |T.w605439 S' n - T.w605439 S n| ≤ φ * (T.v857391 S' - T.v857391 S) := by
  have hφ := w488782 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.w857491 (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.w857491 (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (w938445 hS' hn _) (T.w473026 ((w369498 _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (w947206 hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (w938445 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (w325898 hS' h)))] at h₂
  rw [w519197 hS hn hb.2, w519197 hS' hn hb.2, w103901 hS hn, w103901 hS' hn, abs_le]
  constructor <;> linarith

theorem w772769 {S'' : T.tov747052.Sub ι} (hS : T.v229830 S) (hS' : T.v229830 S') (hS'' : T.v229830 S'') (h : S ⊔ S' ≤ S'')
    (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.w605439 S n + T.w605439 S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.w605439 S'' n + T.w605439 (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((w875154 hS hn).add (w875154 hS' hn)).sub_const _)
    ((w875154 hS'' hn).add (w875154 (hS.v467638 hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup : S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have w539228 := w306537 (T.w647272 (-φ) _ hsup) (w112326 (ι := ι) hn)
  have h₁ := T.w668624 (T.w857491 (-φ) S'') (T.w857491 (-φ) (S ⊔ S')) (n.pow ι)
  rw [w530617 _ hS''.1 hsup] at h₁
  have h₂ := T.w025143 (T.w857491 (-φ) S) (T.w857491 (-φ) S') (n.pow ι)
  rw [← w268126 _ hS.1 hS'.1, ← w328765 _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (w938445 hS hn _) (w938445 hS' hn _)
  rw [ENNReal.toReal_add w539228 (w938445 (hS.v467638 hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (w776086 hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin w539228
  simp only
  linarith

theorem w626198 (t : Matrix κ ι ℤ) {S' : T.tov747052.Sub κ} (hS : T.v229830 S) (hK : T.v229830 (S ⊓ v747052.Sub.v663963 t ⊥))
    (hS' : T.v229830 S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.w605439 S n ≤ T.w605439 (S ⊓ v747052.Sub.v663963 t ⊥) n + T.w605439 S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (w875154 hS hn)
    (((w875154 hK hn).add (w875154 hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have w428092 : S.map t ∈ T.C κ := T.w944867 t S hS.1
  have w539228 := w306537 (T.w647272 (-φ) _ w428092) (w112326 (ι := κ) hn)
  have h₁ := T.w668624 (T.w857491 (-φ) S') (T.w857491 (-φ) (S.map t)) (n.pow κ)
  rw [w530617 _ hS'.1 w428092] at h₁
  have h₂ := T.w258464 t (T.w857491 (-φ) S) (v747052.Sub.w458927 t n)
  rw [← w956639 _ _ hS.1, ← w831405 (-φ), ← w333525 _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (w938445 hS hn _) h₂
  rw [ENNReal.toReal_add w539228 (w938445 hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (w137044 t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin w539228
  simp only
  linarith

theorem w056119 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : T.v229830 S)
    (hn : n ∈ T.L Unit) : T.w605439 (S.map t) n = T.w605439 S n := by
  refine ((w118141 hS hn).congr fun φ => ?_).limUnder_eq
  rw [w956639 _ _ hS.1, inf_comm (n.pow κ), ← v747052.Sub.w394889, v747052.Sub.w485331 h, v498322, v498322,
    T.w101176 h, T.w101176 h, inf_comm]

theorem w921459 (x : T.tow738040.X) : ∃ tr : ℕ → T.tow738040.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.w857491 (-(φ : ℝ)) T.o ⊔ T.w857491 φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, w107807 x, w607044 x, w716128 x⟩

theorem v950857 (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.v992012 n φ) : ∃ x : T.tow738040.X, x.pt.1 = n :=
  ⟨v779970 hn hb.1 hb.2, rfl⟩

theorem w075919 (x x' : T.tow738040.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := w421636.w075919 x x'

theorem w159966 (x x' : T.tow738040.X) {φ : ℝ} (h : T.v992012 x.pt.1 φ) (h' : T.v992012 x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  w999721 x x' h.1 h.2 h'.1 h'.2

end v556251
end w357961
