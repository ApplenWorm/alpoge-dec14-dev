module

public import P.M60130
import P.M82066
import P.M00142
import P.M23512
import P.M42445
import P.M53546

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961
open w521115 v556251

theorem w521115.w055887 (d β : ℝ) :
    Integrable fun b => w228818 d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => w026986 zero_le_one (sub_le_sub_right h β))
      (w026986 zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((w218560 d).comp_sub_right β).add steps

variable {N : Type} [w855532 N] [DecidableEq N] {Q : w142571 N → Prop} {f : w473935 N}

namespace w733841
variable (R : w733841 Q f) (hQ : w518198 Q) (hf : v602443 Q f) (hp : w478303 Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 N ρ κ} (hs : s.v225906 Q)
include hQ hf hp hs

theorem w421419 (b : ℝ) : R.w752587 s b ∈ R.T.C ρ := w603950 _ fun i => (R.w696797 hQ hf hp (hs.1 i) _).1.1

theorem w242438 (b : ℝ) : R.w752587 s b ≤ R.T.o.pow ρ := w133102 fun i => (R.w696797 hQ hf hp (hs.1 i) _).1

theorem w836522 : Antitone (R.w752587 s) := fun _ _ h =>
  w083745.v199028 _ fun i => R.w185364 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem w641484 {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.w752587 (s.v563462 ξ) b = R.w752587 s (b / ξ) := by
  refine congrArg (v747052.Sub.v814383 s.v) (funext fun i => ?_)
  rw [← R.w822552 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem w686345 {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.w282760 (R.w752587 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.v857391 (R.T.v609327 (R.w752587 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.w696797 hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.w696797 hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (w026986 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => w055887 (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (w055887 (s.x i).norm (s.β i)).abs)
  · have h := (w882974 (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (w476043 (w253585 (R.w421419 hQ hf hp hs b)
        (R.w242438 hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((w584630 fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem w697209 : Antitone fun b => R.T.v609327 (R.w752587 s b) := fun x y h =>
  w081381 (R.w421419 hQ hf hp hs y) (R.w421419 hQ hf hp hs x) (R.w242438 hQ hf hp hs x)
    (R.w836522 hQ hf hp hs h)

theorem w518205 :
    Integrable fun b => R.T.v857391 (R.T.v609327 (R.w752587 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.w686345 hQ hf hp hs
    (fun x _ h => v517067.w332222 (w253585 (R.w421419 hQ hf hp hs x) (R.w242438 hQ hf hp hs x)).1.2.1
      (R.w697209 hQ hf hp hs h) zero_le_one) one_pos
    (fun b => w837509 (R.w421419 hQ hf hp hs b) (R.w242438 hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem w581392 {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.w282760 (R.w752587 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.w686345 hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (v517067.w332222 (R.w242438 hQ hf hp hs x) (R.w836522 hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => w837509 (R.w421419 hQ hf hp hs b) (R.w242438 hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem w649226 : v747052.Sub.v814383 s.v (fun i => R.T.w857491 (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.tow738040.w119062 (w191138 hs.2) fun i => w366062 _ (R.w213857 (hs.1 i))

theorem w197838 {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.w282760 (R.w752587 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine w161612 (R.w649226 hs) (R.w421419 hQ hf hp hs) (R.w242438 hQ hf hp hs)
    (R.w836522 hQ hf hp hs) (fun b => ?_) hφ (R.w581392 hQ hf hp hs hφ)
  have mem := fun i b => (R.w696797 hQ hf hp (hs.1 i) b).1.1
  rw [w752587, w916138 _ _ fun i => mem i _]
  refine w083745.v199028 _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, w571527 _ _ (mem i _)]
  exact (w369498 _ (R.T.w647272 _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.w807556 hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem w033515 :
    f s ≤ ∫ b, (R.T.v857391 (R.T.v609327 (R.w752587 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => w253585 (R.w421419 hQ hf hp hs b) (R.w242438 hQ hf hp hs b)
  have mem := fun i b => (R.w696797 hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, w907786⟩ := w817543 (fun b => (sat b).1) (R.w697209 hQ hf hp hs)
    (R.w518205 hQ hf hp hs)
  rw [← R.value s hs, ← w907786]
  refine v517067.w775045 hn (R.w649226 hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.w647272 (s.β i) n sup.1
  have le : (R.U (s.x i)).v345744 (fun j => s.v j i) ≤ R.T.w857491 (s.β i) n := by
    refine w256938 (mem i) (R.w807556 hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.w617739 (s.x i) b).v345744 (fun j => s.v j i) ≤ R.T.v609327 (R.w752587 s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, w752587] using
        w083745.w603152 s.v (fun i' => R.w617739 (s.x i') (b + s.β i - s.β i')) i
    refine ((w369498 _ (R.T.w944867 _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, w571527 _ _ (sat _).1.1]
    exact (w369498 _ (R.T.w647272 _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have w356441 := (w369498 (-s.β i) (R.T.w944867 _ _ hU) hn').2 le
  rw [← w571527 _ _ sup.1, neg_add_cancel, w033000 sup.1] at w356441
  exact (w762394 _ _ hU).ge.trans w356441
end w733841

end w357961
