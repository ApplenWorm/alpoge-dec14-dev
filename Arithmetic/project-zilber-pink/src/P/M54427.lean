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
  have hI : ∀ a c : ℝ, Integrable ((Set.Ico a c).indicator fun _ => (1 : ℝ)) := fun a c =>
    (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  refine (((w218560 d).comp_sub_right β).add ((hI 0 β).sub (hI β 0))).congr
    (Eventually.of_forall fun b => ?_)
  rcases lt_or_ge b 0 with h0 | h0 <;> rcases lt_or_ge b β with hb | hb <;>
    simp [sub_neg, h0, hb, not_le_of_gt, not_lt_of_ge]
  all_goals ring

variable {N : Type} [w855532 N] [DecidableEq N] {Q : w142571 N → Prop} {f : w473935 N}

namespace w733841
variable (R : w733841 Q f) (hQ : w518198 Q) (hf : v602443 Q f) (hp : w478303 Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 N ρ κ} (hs : s.v225906 Q)
include hQ hf hp hs

theorem w421419 (b : ℝ) : R.w752587 s b ∈ R.T.C ρ :=
  w603950 s.v fun i => (R.w696797 hQ hf hp (hs.1 i) _).1.1

theorem w242438 (b : ℝ) : R.w752587 s b ≤ R.T.o.pow ρ :=
  w133102 fun i => (R.w696797 hQ hf hp (hs.1 i) _).1

theorem w836522 : Antitone (R.w752587 s) := fun _ _ h =>
  w083745.v199028 s.v fun i => R.w185364 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem w641484 {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.w752587 (s.v563462 ξ) b = R.w752587 s (b / ξ) := by
  refine congrArg (v747052.Sub.v814383 s.v) (funext fun i => ?_)
  rw [← R.w822552 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']; rfl

theorem w686345 {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.w282760 (R.w752587 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.v857391 (R.T.v609327 (R.w752587 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  set st : ℝ → ℝ := fun b => if b < 0 then 1 else 0
  set t : κ → ℝ → ℝ := fun i b => w228818 (s.x i).norm (b - s.β i)
  have w749061 : ∀ i b, R.T.v857391 (R.w617739 (s.x i) (b - s.β i)) = t i b := fun i b =>
    (R.w696797 hQ hf hp (hs.1 i) _).2
  have pure : ∀ b i, R.T.v229830 (R.w617739 (s.x i) (b - s.β i)) := fun b i => (R.w696797 hQ hf hp (hs.1 i) _).1
  have lo : ∀ b, ∑ j, t (c j) b ≤ g b := fun b => by
    simpa only [w749061] using (w882974 (pure b) hc hφ).trans (low b)
  have hi : ∀ b, g b ≤ ∑ i, t i b := fun b => by
    simpa only [w749061] using (high b).trans (w584630 (pure b))
  have card : ∀ b, g b ≤ Fintype.card ρ := fun b => (high b).trans <| by
    simpa only [w083745.w892834] using w083745.w871111 (R.w421419 hQ hf hp hs b) w909028 le_rfl
      (R.w242438 hQ hf hp hs b)
  have bound : Integrable fun b => ∑ j, |t (c j) b - st b| + ∑ i, |t i b - st b| :=
    (integrable_finsetSum _ fun j _ => (w055887 _ _).abs).add
      (integrable_finsetSum _ fun i _ => (w055887 _ _).abs)
  refine bound.mono' ((anti.measurable.sub (w026986 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun b => ?_)
  have h₁ := Finset.abs_sum_le_sum_abs (fun j => t (c j) b - st b) Finset.univ
  have h₂ := Finset.abs_sum_le_sum_abs (fun i => t i b - st b) Finset.univ
  have h₃ : 0 ≤ ∑ i, |t i b - st b| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  by_cases hb : b < 0 <;> simp only [st, hb, ↓reduceIte, mul_one, mul_zero, sub_zero] at h₁ h₂ ⊢ <;>
    constructor <;> linarith [lo b, hi b, card b, abs_le.1 h₁, abs_le.1 h₂]

theorem w697209 : Antitone fun b => R.T.v609327 (R.w752587 s b) := fun _ _ h =>
  w081381 (R.w421419 hQ hf hp hs _) (R.w421419 hQ hf hp hs _) (R.w242438 hQ hf hp hs _) (R.w836522 hQ hf hp hs h)

theorem w518205 :
    Integrable fun b => R.T.v857391 (R.T.v609327 (R.w752587 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.w686345 hQ hf hp hs (fun _ _ h => w083745.w871111 (R.w421419 hQ hf hp hs _)
    (R.w421419 hQ hf hp hs _) (R.w242438 hQ hf hp hs _) (R.w836522 hQ hf hp hs h)) one_pos
    (fun b => w837509 (R.w421419 hQ hf hp hs b) (R.w242438 hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem w581392 {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.w282760 (R.w752587 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.w686345 hQ hf hp hs (fun _ _ h => div_le_div_of_nonneg_right
    (w083745.w332222 (R.w242438 hQ hf hp hs _) (R.w836522 hQ hf hp hs h) φ) hφ.le) hφ (fun _ => le_rfl)
    fun b => w837509 (R.w421419 hQ hf hp hs b) (R.w242438 hQ hf hp hs b) hφ

private theorem w364891 (b : ℝ) :
    R.T.w857491 (-b) (R.w752587 s b) ≤ v747052.Sub.v814383 s.v fun i => R.T.w857491 (-s.β i) (R.U (s.x i)) := by
  have mem : ∀ i, R.w617739 (s.x i) (b - s.β i) ∈ R.T.C Unit := fun i => (R.w696797 hQ hf hp (hs.1 i) _).1.1
  rw [w733841.w752587, w916138 _ _ mem]
  refine w083745.v199028 s.v fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, w571527 _ _ (mem i),
    w369498 _ (R.T.w647272 _ _ (mem i)) (R.mem _ (hs.1 i))]
  exact (R.w807556 hQ hf hp (hs.1 i)).2.1 _ ⟨b - s.β i, rfl⟩

private theorem w649226 : v747052.Sub.v814383 s.v (fun i => R.T.w857491 (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ := by
  have hC := w603950 s.v fun i => R.T.w647272 (-s.β i) _ (R.mem _ (hs.1 i))
  exact w981177 hC fun φ => w161612 (w919793 φ hC) (R.w421419 hQ hf hp hs)
    (R.w242438 hQ hf hp hs) (R.w836522 hQ hf hp hs)
    (fun b => (R.w364891 hQ hf hp hs b).trans (w460724 φ _)) one_pos (R.w581392 hQ hf hp hs one_pos)

theorem w197838 {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.w282760 (R.w752587 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s :=
  R.value s hs ▸ w161612 (R.w649226 hQ hf hp hs) (R.w421419 hQ hf hp hs) (R.w242438 hQ hf hp hs)
    (R.w836522 hQ hf hp hs) (R.w364891 hQ hf hp hs) hφ (R.w581392 hQ hf hp hs hφ)

theorem w033515 :
    f s ≤ ∫ b, (R.T.v857391 (R.T.v609327 (R.w752587 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hS := fun b => w253585 (R.w421419 hQ hf hp hs b) (R.w242438 hQ hf hp hs b)
  obtain ⟨n, w607361, hn, w907786⟩ := v556251.w817543 (fun b => (hS b).1) (R.w697209 hQ hf hp hs)
    (R.w518205 hQ hf hp hs)
  have w929843 : n ∈ R.T.C ρ := hn.1
  have up : ∀ {X : R.T.Sub ρ}, X ∈ R.T.C ρ → ∀ t, R.T.w857491 (-t) X ≤ n ↔ X ≤ R.T.w857491 t n := fun hX t => by
    rw [← w369498 (-t) hX (R.T.w647272 t n w929843), ← w571527 _ _ w929843, neg_add_cancel, w033000 w929843]
  rw [← R.value s hs, ← w907786]
  refine v517067.w775045 w607361 (R.w649226 hQ hf hp hs) (Finset.sup_le fun i _ => ?_)
  have w815496 : ∀ b, R.w617739 (s.x i) b ∈ R.T.C Unit := fun b => (R.w696797 hQ hf hp (hs.1 i) b).1.1
  have w570701 : ∀ {V}, V ∈ R.T.C Unit → v747052.Sub.v345744 (fun j => s.v j i) V ∈ R.T.C ρ := fun h => R.T.w944867 _ _ h
  rw [← w762394 _ _ (R.mem _ (hs.1 i))]
  refine (up (w570701 (R.mem _ (hs.1 i))) _).2 (w256938 w815496 (R.w807556 hQ hf hp (hs.1 i)) _
    (R.T.w647272 _ n w929843) fun b => (up (R.T.w647272 _ _ (w570701 (w815496 b))) _).1 ?_)
  rw [← w571527 _ _ (w570701 (w815496 b)), show -s.β i + -b = -(b + s.β i) by ring]
  refine le_trans ((w369498 _ (w570701 (w815496 b)) (hS _).1.1).2 (le_trans ?_ (hS _).2.1)) (hn.2.1 _ ⟨b + s.β i, rfl⟩)
  have := w083745.w603152 s.v (fun k => R.w617739 (s.x k) (b + s.β i - s.β k)) i
  simp only [add_sub_cancel_right] at this
  exact this
end w733841

end w357961
