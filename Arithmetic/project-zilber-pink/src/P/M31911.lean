module
public import P.M27550
public import P.M08934
public import P.M90890
public import P.M83406
public import P.M85652
public import P.M58991
public import P.M17602

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w832911
open w357961 w903466 v767560 w080701

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

namespace w814914

theorem w519888 (ν : h.v001272) (p : v921748 L) {S S' : h.W.M.Sub Unit} (hS : h.W.v968609 S) (hS' : h.W.v968609 S') :
    (h.v485645 p).T.w605439 ((h.v485645 p).w199037 S) (ν.n p).pt.1 + (h.v485645 p).T.w605439 ((h.v485645 p).w199037 S') (ν.n p).pt.1 -
        ((h.w683382 p).w640768 S S').toReal ≤
      (h.v485645 p).T.w605439 ((h.v485645 p).w199037 (S ⊔ S')) (ν.n p).pt.1 +
        (h.v485645 p).T.w605439 ((h.v485645 p).w199037 (S ⊓ S')) (ν.n p).pt.1 := by
  have hfin := w685703.w653412 h S S' hS hS' p
  have w562577 : (h.v485645 p).w199037 (S ⊓ S') = (h.v485645 p).w199037 S ⊓ (h.v485645 p).w199037 S' := (h.w683382 p).w569206 S S'
  rw [w562577]
  exact v556251.w772769 ((h.w683382 p).w087250 S).1 ((h.w683382 p).w087250 S').1 ((h.w683382 p).w087250 (S ⊔ S')).1
    (sup_le ((h.w683382 p).w199037.mono le_sup_left) ((h.w683382 p).w199037.mono le_sup_right)) hfin (ν.n p).pt.2

theorem w658201 (p : v921748 L) {S S' : h.W.M.Sub Unit} (hS : h.W.v968609 S) (hS' : h.W.v968609 S') :
    val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
      ((h.w683382 p).w640768 S S').toReal := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hc := (h.res p).w817150 (tov129527 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1)) (S.w530411 S')
  rw [w685703.w021551, w685703.w958139, (h.res p).w099784,
    w685703.w246110, w685703.w958139, ← w685703.w302537] at hc
  have ht := ENNReal.toReal_mono (w685703.w653412 h S S' hS hS' p) hc
  rw [w322504.w377411] at ht
  unfold w919496.rel at ht
  rw [inf_eq_right.2 hA1] at ht
  exact ht

theorem w047307 (p : v921748 L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.v968609 S) (hS' : h.W.v968609 S') :
    w530770 (w560912.v777704 ((h.res p).red S)) u + w530770 (w560912.v777704 ((h.res p).red S')) u - ((h.w683382 p).w640768 S S').toReal ≤
      w530770 (w560912.v777704 ((h.res p).red (S ⊔ S'))) u + w530770 (w560912.v777704 ((h.res p).red (S ⊓ S'))) u := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hA2 : (h.res p).red (S ⊓ S') ≤ (h.res p).red S ⊓ (h.res p).red S' :=
    le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right)
  obtain ⟨w802905, -⟩ := w163499 u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA1
  obtain ⟨-, w538570⟩ := w163499 u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA2
  have w942729 := w560912.w057316 u ((h.res p).red S) ((h.res p).red S')
  have m1 := w919496.w391512 ((h.res p).red S) ((h.res p).red S')
  have w066881 : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp only [w322504.w230914, (h.res p).w884336]
    exact w322504.w863387 S S'
  have hγ := w658201 h p hS hS'
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at w538570
  have e : (lo + 1) * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) =
      lo * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) +
        (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) := by ring
  linarith

end w814914

theorem w073836 (ν : h.v001272) (s : Finset (v921748 L)) (u : ∀ p : v921748 L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : v921748 L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    (w850081 : ∀ p, (u p).v463997 = 0) {S S' : h.W.M.Sub Unit} (hS : h.W.v968609 S) (hS' : h.W.v968609 S') :
    w344779 h ν s u S + w344779 h ν s u S' - 4 ≤ w344779 h ν s u (S ⊔ S') + w344779 h ν s u (S ⊓ S') := by
  classical
  have hw : ∀ p : v921748 L, 0 ≤ h.w866283 p := fun p => by
    show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hdisj : Disjoint ν.supp s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    exact hs p hps p hp rfl
  have w795580 := v166225.w015841 h S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union hdisj] at w795580
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at w795580
  have h1 : ∑ p ∈ ν.supp, (h.w866283 p * (h.v485645 p).T.w605439 ((h.v485645 p).w199037 S) (ν.n p).pt.1 +
        h.w866283 p * (h.v485645 p).T.w605439 ((h.v485645 p).w199037 S') (ν.n p).pt.1) ≤
      ∑ p ∈ ν.supp, (h.w866283 p * (h.v485645 p).T.w605439 ((h.v485645 p).w199037 (S ⊔ S')) (ν.n p).pt.1 +
        h.w866283 p * (h.v485645 p).T.w605439 ((h.v485645 p).w199037 (S ⊓ S')) (ν.n p).pt.1 +
        h.w866283 p * ((h.w683382 p).w640768 S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (w814914.w519888 h ν p hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  have h2 : ∑ p ∈ s, (h.w866283 p * w530770 (w560912.v777704 ((h.res p).red S)) (u p) +
        h.w866283 p * w530770 (w560912.v777704 ((h.res p).red S')) (u p)) ≤
      ∑ p ∈ s, (h.w866283 p * w530770 (w560912.v777704 ((h.res p).red (S ⊔ S'))) (u p) +
        h.w866283 p * w530770 (w560912.v777704 ((h.res p).red (S ⊓ S'))) (u p) +
        h.w866283 p * ((h.w683382 p).w640768 S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (w814914.w047307 h p (u p) (lo p) (hlo p) (hhi p) hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  simp only [Finset.sum_add_distrib] at h1 h2
  unfold w344779
  linarith

end w883580.Field.w832911
