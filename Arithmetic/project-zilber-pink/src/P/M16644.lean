module
public import P.M19620
public import P.M83562

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

theorem w654287 {Λ : Type*} [w694147 Λ] (x : w560912 Λ) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, x.v008408 {c} = 0 := by
  have w713276 : MeasureTheory.volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨c, hc, hc'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae w713276
    (MeasureTheory.ae_restrict_of_ae (w560912.w047084.w419733 x))
  exact ⟨c, hc, hc'⟩

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def w423370 (S : h.W.M.Sub Unit) : Prop := ∀ g : w354531 v642603, (h.W.act.hom g).app Unit S = S

structure w569171 (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.w423370 (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, w322504.w553964 (T ⊓ A j) = w322504.w553964 T
  w821279 : ∀ i j, i ≠ j → A i ⊓ A j = ⊥
  atom : ∀ S, h.w423370 S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

theorem w118758 (g : w354531 v642603) :
    (h.W.act.hom g).app Unit ⊤ = ⊤ ∧ (h.W.act.hom g).app Unit ⊥ = ⊥ := by
  have e : ∀ a, (h.W.act.hom g).app Unit ((0 : h.W.M.F).step a) = (0 : h.W.M.F).step a := fun a => by
    rw [← w058570.w372066, w058570.w396783]
  have e0 := e 0
  have e1 := e 1
  rw [w560912.w767154, if_pos le_rfl] at e0
  rw [w560912.w767154, if_neg (by norm_num)] at e1
  exact ⟨e0, e1⟩

theorem w585603 (g : w354531 v642603) (S : h.W.M.Sub Unit) :
    g • (w560912.v777704 S : h.W.M.F) = w560912.v777704 ((h.W.act.hom g).app Unit S) := by
  obtain ⟨ht, hb⟩ := h.w118758 g
  apply w560912.ext
  funext a
  rw [w058570.v050755, w058570.w372066]
  by_cases h0 : a ≤ 0
  · rw [w560912.w810909 _ h0, w560912.w810909 _ h0, ht]
  · by_cases h1 : a ≤ 1
    · rw [w560912.w429276 _ (lt_of_not_ge h0) h1, w560912.w429276 _ (lt_of_not_ge h0) h1]
    · rw [w560912.w768250 _ (lt_of_not_ge h1), w560912.w768250 _ (lt_of_not_ge h1), hb]

theorem w470280 (S : h.W.M.Sub Unit) : h.w423370 S ↔ w610132 (w560912.v777704 S : h.W.M.F) := by
  constructor
  · intro hS g
    rw [h.w585603, hS g]
  · intro hS g
    have e := congrArg (fun y : h.W.M.F => y.step 1) ((h.w585603 g S).symm.trans (hS g))
    simpa only [w560912.w429276 _ one_pos le_rfl] using e

theorem w424183 (p : h.W.M.F) (hp : w610132 p) (a : ℝ) : h.w423370 (p.step a) := fun g => by
  rw [← w058570.w372066, ← w058570.v050755, hp g]

theorem w252646 {S T : h.W.M.Sub Unit} (hS : h.w423370 S) (hT : h.w423370 T) :
    h.w423370 (S ⊓ T) := fun g => by
  have k : w322504.w289513 (h.W.act.hom g) := h.W.w610832 g
  have e := k.w033042 (ι := Unit) (fun b : Bool => cond b S T)
  rw [iInf_bool_eq, iInf_bool_eq] at e
  simpa [hS g, hT g] using e

theorem w486495 : w322504.w553964 (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [w322504.w038050, h.W.mass, Fintype.card_unit]; norm_num

theorem w601327 (S : h.W.M.Sub Unit) : 0 ≤ w322504.w553964 S := by
  have := w322504.w367611.monotone (bot_le : (⊥ : h.W.M.Sub Unit) ≤ S)
  rwa [w322504.w629957] at this

theorem w595544 (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < w322504.w553964 S := by
  have := w322504.w367611 (bot_lt_iff_ne_bot.2 h0)
  rwa [w322504.w629957] at this

theorem w696926 (S : h.W.M.Sub Unit) (y : h.W.M.F) (hy : ∀ a ≤ 0, y.step a = ⊤) :
    0 ≤ w530770 (w560912.v777704 S) y := by
  rw [w560912.w881173]
  apply MeasureTheory.integral_nonneg
  intro a
  simp only [Pi.zero_apply]
  by_cases ha : a ≤ 0
  · simp only [hy a ha, inf_top_eq, if_pos ha, sub_self, le_refl]
  · rw [if_neg ha, sub_zero, w322504.w230914]
    exact h.w601327 _

theorem w185643 (S : h.W.M.Sub Unit) (hS : h.w423370 S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ w322504.w553964 S := by
  have hp : w610132 (w560912.v777704 S : h.W.M.F) := (h.w470280 S).1 hS
  have e := h.w390782 (w560912.v777704 S) hp (w560912.v777704 S)
  rw [finsum_eq_sum_of_fintype, w560912.w489059, w322504.w230914] at e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ w530770 (w560912.v777704 S) (h.w708684 σ (w560912.v777704 S)) :=
    fun σ _ => h.w696926 S _ fun a ha => by
      rw [w708684, w560912.w040377, w560912.w810909 _ ha]; exact h.w904795 σ
  have h1 : w530770 (w560912.v777704 S) (h.w708684 1 (w560912.v777704 S)) = w322504.w553964 S := by
    rw [(h.w796744 1 1 _).2, w560912.w229852, inf_idem, w322504.w230914]
  have hle := Finset.single_le_sum hnn (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [h1, e] at hle
  have hpos := h.w595544 S h0
  have h2 : 1 ≤ (Fintype.card h.D : ℝ) * w322504.w553964 S := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hc : (0 : ℝ) < Fintype.card h.D := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact (div_le_iff₀' hc).2 h2

theorem w866575 (S : h.W.M.Sub Unit) (hS : h.w423370 S) :
    ∃ S', h.w423370 S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
  have hp : w610132 (w560912.v777704 S : h.W.M.F) := (h.w470280 S).1 hS
  obtain ⟨p', hp', w339905, hsum⟩ := h.v991666 _ hp
  obtain ⟨a, ⟨ha0, w350689⟩, hla⟩ := w654287 (w560912.v777704 S : h.W.M.F) 0 1 one_pos
  have w424931 : (w560912.v777704 S : h.W.M.F).step a = S := w560912.w429276 _ ha0 w350689.le
  refine ⟨p'.step (-a), h.w424183 p' hp' _, ?_, fun T => ?_⟩
  · have hc := w339905.v538817 hla
    rw [w424931] at hc
    exact hc.inf_eq_bot
  · have hk : w560912.w911999 (w560912.v777704 S) p' T := hsum (w560912.v777704 T)
    have e := (w339905.w023243 T).1 hk a hla
    rwa [w424931] at e


def w887188 (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop :=
  (∀ j, h.w423370 (A j)) ∧ (∀ j, A j ≠ ⊥) ∧ (∀ T : h.W.M.Sub Unit, ∑ j, w322504.w553964 (T ⊓ A j) = w322504.w553964 T) ∧
    ∀ i j, i ≠ j → A i ⊓ A j = ⊥

theorem w138367 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.w887188 k A) : k ≤ Fintype.card h.D := by
  obtain ⟨hf, hb, hs, -⟩ := hA
  have e := hs ⊤
  simp only [top_inf_eq] at e
  rw [h.w486495] at e
  have hle : ∑ _j : Fin k, (1 / (Fintype.card h.D : ℝ)) ≤ ∑ j, w322504.w553964 (A j) :=
    Finset.sum_le_sum fun j _ => h.w185643 _ (hf j) (hb j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  rw [mul_one_div, div_le_one hd] at hle
  exact_mod_cast hle

theorem w010293 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.w887188 k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.w423370 S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.w887188 (k + 1) B := by
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', w497543, hsplit⟩ := h.w866575 S hS
  have hle : ∀ i, Function.update A j (A j ⊓ S) i ≤ A i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self]; exact inf_le_left
    · rw [Function.update_of_ne hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      w322504.w553964 (T ⊓ A j) = w322504.w553964 (T ⊓ (A j ⊓ S)) + w322504.w553964 (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have hbot : (T ⊓ A j ⊓ S) ⊓ (T ⊓ A j ⊓ S') = ⊥ :=
      eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) w497543.le)
    have m := w322504.w863387 (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, hbot, w322504.w629957, add_zero] at m
    rw [m, inf_assoc, inf_assoc]
  have key : ∀ i, (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
      rw [inf_comm]; exact w497543.le
    · exact eq_bot_iff.2 (le_trans (inf_le_inf inf_le_left (hle i)) (hd j i (Ne.symm hi)).le)
  refine ⟨Fin.cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.w252646 (hf j) hS'
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h.w252646 (hf i) hS
      · rw [Function.update_of_ne hi]; exact hf i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      intro e
      have e' := hsplit (A j)
      rw [e, sup_bot_eq] at e'
      exact h2 e'.symm
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hb i
  · intro T
    have e1 : ∑ i, w322504.w553964 (T ⊓ Function.update A j (A j ⊓ S) i) =
        w322504.w553964 (T ⊓ (A j ⊓ S)) + ∑ i ∈ Finset.univ.erase j, w322504.w553964 (T ⊓ A i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e1]
    linarith
  · intro i i' hii'
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa only [Fin.cons_zero, Fin.cons_succ] using key i'
    | succ i =>
      induction i' using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, inf_comm] using key i
      | succ i' =>
        simp only [Fin.cons_succ]
        have w713276 : i ≠ i' := fun e => hii' (by rw [e])
        exact eq_bot_iff.2 (le_trans (inf_le_inf (hle i) (hle i')) (hd i i' w713276).le)

theorem w038612 : ∃ k ≤ Fintype.card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.w569171 k A := by
  classical
  have hd : 1 ≤ Fintype.card h.D := Fintype.card_pos_iff.2 h.b.index_nonempty
  have hP1 : ∃ A : Fin 1 → h.W.M.Sub Unit, h.w887188 1 A := by
    refine ⟨fun _ => ⊤, fun _ g => (h.w118758 g).1, fun _ e => ?_, fun T => by simp, ?_⟩
    · have e0 : (⊤ : h.W.M.Sub Unit) = ⊥ := e
      have e' := h.w486495
      rw [e0, w322504.w629957] at e'
      norm_num at e'
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, hA⟩ := Nat.findGreatest_spec (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.w887188 k A) hd hP1
  refine ⟨_, Nat.findGreatest_le _, A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun S hS j => ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.w010293 hA j S hS hc.1 hc.2
  have := Nat.le_findGreatest (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.w887188 k A)
    (h.w138367 hB) ⟨B, hB⟩
  omega

theorem w684337 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.w569171 k A) (q : h.W.M.F) (hq : w610132 q)
    (h0 : ∀ j, w530770 (w560912.v777704 (A j)) q = 0) (a : ℝ) (ha : 0 < a) : q.step a = ⊥ := by
  have w562577 : ∀ j, q.step a ⊓ A j = ⊥ := by
    intro j
    rw [inf_comm]
    rcases hA.atom _ (h.w424183 q hq a) j with e | e
    · exact e
    · exfalso
      have w010422 : A j ≤ q.step a := by rw [← e]; exact inf_le_right
      have hpos := h.w595544 _ (hA.ne_bot j)
      have hint := w560912.w164374 (A j) q
      have hic : MeasureTheory.Integrable ((Set.Ioc 0 a).indicator fun _ => w322504.w553964 (A j)) :=
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioc
      have hmono : ∫ b, (Set.Ioc 0 a).indicator (fun _ => w322504.w553964 (A j)) b ≤
          ∫ b, (val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0) := by
        refine MeasureTheory.integral_mono hic hint fun b => ?_
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hb : b ≤ a
        · have hm : A j ⊓ q.step b = A j := inf_eq_left.2 (w010422.trans (q.anti hb))
          rw [hm]
          by_cases w055743 : b ≤ 0
          · rw [if_pos w055743, if_neg (fun hh => absurd hh.1 (not_lt.2 w055743)), sub_self]
          · rw [if_neg w055743, if_pos ⟨lt_of_not_ge w055743, hb⟩, sub_zero, w322504.w230914]
        · have w055743 : ¬ b ≤ 0 := fun hh => hb (hh.trans ha.le)
          rw [if_neg (fun hh => hb hh.2), if_neg w055743, sub_zero, w322504.w230914]
          exact h.w601327 _
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, ← w560912.w881173, h0 j,
        MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hmono
      nlinarith
  have e := hA.sum (q.step a)
  simp only [w562577, w322504.w629957, Finset.sum_const_zero] at e
  by_contra w713276
  exact (h.w595544 _ w713276).ne e

theorem w394502 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.w569171 k A) (p : h.W.M.F) (hp : w610132 p)
    (h0 : ∀ j, w530770 p (w560912.v777704 (A j)) = 0) : p = 0 := by
  obtain ⟨p', hp', w339905, hsum⟩ := h.v991666 p hp
  have w918091 : ∀ j, w530770 (w560912.v777704 (A j)) p = 0 := fun j => by rw [w044525]; exact h0 j
  have h1 : ∀ j, w530770 (w560912.v777704 (A j)) p' = 0 := fun j => by linarith [hsum (w560912.v777704 (A j)), w918091 j]
  have hpos := h.w684337 hA p hp w918091
  have w842435 := h.w684337 hA p' hp' h1
  have hneg : ∀ a < 0, p.step a = ⊤ := by
    intro a ha
    obtain ⟨c, ⟨hac, hc0⟩, hlc⟩ := w654287 p a 0 ha
    have hc := w339905.v538817 hlc
    rw [w842435 (-c) (by linarith)] at hc
    have htop : p.step c = ⊤ := by simpa using hc.sup_eq_top
    exact top_le_iff.1 (by rw [← htop]; exact p.anti hac.le)
  apply w560912.ext
  funext a
  rw [w560912.w767154]
  split_ifs with ha
  · rcases ha.lt_or_eq with ha | ha
    · exact hneg a ha
    · rw [ha, p.left 0]
      exact le_antisymm le_top (le_iInf₂ fun b hb => (hneg b hb).ge)
  · exact hpos a (lt_of_not_ge ha)

theorem w284214 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.w569171 k A) (x y : h.W.M.F) :
    (w521195 x ↔ ∀ j, w530770 x (w560912.v777704 (A j)) = 0) ∧
      (∀ j, w530770 (x ⊞₂ y) (w560912.v777704 (A j)) = w530770 x (w560912.v777704 (A j)) + w530770 y (w560912.v777704 (A j))) ∧
      ∀ j, |w530770 x (w560912.v777704 (A j))| ≤ w225675 (w962033 x) := by
  have hfix : ∀ j, w610132 (w560912.v777704 (A j) : h.W.M.F) := fun j => (h.w470280 _).1 (hA.fixed j)
  have hpr : w610132 (w962033 x) := (h.w021369 x x 0 1).1
  refine ⟨⟨fun hx j => (h.w999140 x).1 hx _ (hfix j), fun hx => (h.w999140 x).2 fun p hp => ?_⟩,
    fun j => (h.w097699 _ (hfix j) x y).1, fun j => ?_⟩
  · have hz : w962033 x = 0 := h.w394502 hA (w962033 x) hpr fun j => by
      rw [← h.w897943 x _ (hfix j)]; exact hx j
    rw [h.w897943 x p hp, hz, w044525, w087532]
  · rw [h.w897943 x _ (hfix j)]
    have hn : w225675 (w560912.v777704 (A j) : h.W.M.F) ≤ 1 := by
      have e : w225675 (w560912.v777704 (A j) : h.W.M.F) ^ 2 ≤ 1 := by
        rw [← w206583, w560912.w229852, inf_idem, w322504.w230914, ← h.w486495]
        exact w322504.w367611.monotone le_top
      nlinarith [w603083 (w560912.v777704 (A j) : h.W.M.F)]
    calc |w530770 (w962033 x) (w560912.v777704 (A j))| ≤ w225675 (w962033 x) * w225675 (w560912.v777704 (A j) : h.W.M.F) := w248048 _ _
      _ ≤ w225675 (w962033 x) * 1 := mul_le_mul_of_nonneg_left hn (w603083 _)
      _ = w225675 (w962033 x) := mul_one _

end Ext

end w883580.Field
