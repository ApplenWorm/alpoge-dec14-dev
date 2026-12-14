module

public import P.M71742

import P.M31861

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (move w623670)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w151609

theorem w290553 {B : w036615} {x : W.M.F} (hx : B.w662836 x) : w903466.w478944 (B.v480196 W) (B.top W) x := by
  exact ((w036615.w224517 B).w083920.mp (w036615.w626181 hx)).symm

omit [W.IsDense] in
theorem w355368 (B : w036615) : B.v480196 W ⊞₂ B.top W = 0 := by
  exact (w036615.w224517 (W := W) B).symm

theorem w900156 {B : w036615} {x x' : W.M.F} (hx : B.w662836 x) (hx' : B.w662836 x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.v480196 W) ⊞₂ (x ⊞₂ B.v480196 W) = B.v480196 W := by
  have h0 := w355368 (W := W) B
  have ha := w478944.box h0 (w290553 hx') (w290553 (w036615.w208856 B).2)
  rw [← w478944.v084743 h0 ha (w290553 hx), w661912 (x' ⊞₂ B.v480196 W) x,
    ← w478944.v084743 h0 (w290553 hx) (w290553 hx'), e, w661912 (B.top W), h0, w305512]

variable (h : w478944 p η l) (hG : w767388 D η l j G) (g : w234091 p j) (i : ℕ)

include h hG

theorem w264957 :
    ∀ᶠ n in atTop, w560912.w746031 ((w636091 w509575 g i).top W) ((w636091 w509575 g i).v480196 W) (w071100 G n) := by
  filter_upwards [w383206 h hG g i] with n hn
  have o := w036615.w224517 (W := W) (w636091 w509575 g i)
  rw [hn, o.w083920]
  exact w478944.box o (o.w083920.mp (w036615.w626181 (w528607 (w891702 h hG (w479567 g i)).2)))
    (o.w083920.mp (w036615.w043260 (w036544 h hG g i _)))

theorem w554963 : ∀ᶠ n in atTop, w530770 (w071100 G n) ((w636091 w509575 g i).v480196 W) = -(j * v489123 η) ∧
    ∀ x, (w636091 w509575 g i).w662836 x →
      w530770 (w071100 G n) (x ⊞₂ (w636091 w509575 g i).v480196 W) = w530770 (w071100 G n) x - j * v489123 η := by
  filter_upwards [w264957 h hG g i, w049705 h hG (w479567 g i)] with n hk hF
  have hp : w903466.w478944 ((w636091 w509575 g i).v480196 W) ((w636091 w509575 g i).top W) (w071100 G n) :=
    ((w036615.w224517 _).w083920.mp hk).symm
  have hn : w530770 (w071100 G n) ((w636091 w509575 g i).v480196 W) = -(j * v489123 η) := by
    have := hp; rw [w903466.w478944, (w022300 g i).top] at this; linarith
  exact ⟨hn, fun x hx => by rw [w478944.w828581 (w355368 _) (w290553 hx) hp, hn]; ring⟩

theorem w491226 : ∀ᶠ n in atTop, w530770 (w071100 G n) (w686899 D η l j (w864189 (v099498 g i))) = 0 :=
  (w418739 h hG g i).2.mono fun n hn => by rw [← w710765 h hG]; exact (hn ⊥ bot_le).1

theorem w601708 : w419586 G (w864189 (v099498 g i)) ⊞₂ w686899 D η l j (w864189 (v099498 g i)) = (w636091 w509575 g i).top W := by
  rw [(w022300 g i).top]; exact w767388.w427619 h hG (w358161 g i)

theorem w537782 :
    w530770 (G.up (j + 1) (w864189 (v099498 g i))) (w686899 D η l j (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) =
      -(j * v489123 η) := by
  have hu := w358161 (p := p) g i
  have hp := w290553 (w528607 (w891702 h hG (w479567 g i)).2)
  rw [w478944.w828581 (w355368 _) (w290553 (w528607 (w441248 h hG (w479567 g i)).2)) hp, w044525,
    (w767388.w351929 h hG hu).2.1]
  have hm := (w767388.w649889 h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [w903466.w478944, (w022300 g i).top, w044525 _ (w851296 W _)] at hp
  linarith

end w151609

namespace w787681

variable (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : w485894 p γ)

open w151609

include h hG

theorem w572680 (g : w234091 p j) (i : ℕ) : O.w779923 ((w636091 w509575 g i).top W) =
    (O.G' (v099498 g i) ⊞₂ O.Z.F 1 (w135277 (v099498 g i))) ⊞₂ O.w779923 (w686899 D η l j (w864189 (v099498 g i))) := by
  have hd := w479567 g i
  rw [← w601708 h hG g i, ← w586834 O h hG hd]
  refine (O.T.w689340 ?_).2
  filter_upwards [w049705 h hG hd, w165904 h hG hd, w491226 h hG g i] with n a b c
  rw [w601708 h hG g i, (w022300 g i).top, a, b, c]; ring

theorem w744860 (g : w234091 p j) (i : ℕ) : O.w779923 ((w636091 w509575 g i).v480196 W) =
    O.w779923 (w686899 D η l j (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) ⊞₂
      O.w779923 (w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) := by
  have hd := w479567 g i
  have hf := w528607 (w008073 h hG hd).2
  have hC := w528607 (w441248 h hG hd).2
  have e := w900156 hf hC (w601708 h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.w689340 ?_).2
  filter_upwards [w554963 h hG g i, w165904 h hG hd, w491226 h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring

theorem w281128 (i : ℕ) : O.w779923 (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.w186092 1 i := by
  have hd := w479567 (1 : w234091 p j) i
  have hC := w528607 (w441248 h hG hd).2
  have w224517 := O.w043128 h hG 1 i
  have hy := w909883 h hG (D := D) (η := η) (l := l) i
  have add : ∀ᶠ n in atTop, w530770 (w071100 G n) (G.up (j + 1) (w864189 (v099498 1 i)) ⊞₂
      (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W)) =
      w530770 (w071100 G n) (G.up (j + 1) (w864189 (v099498 1 i))) +
        w530770 (w071100 G n) (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W) := by
    filter_upwards [w060543 h hG (w823771 i), w615506 h hG hd, w554963 h hG 1 i,
      w491226 h hG 1 i] with n a b c e
    rw [w981806, ← hy, a, ← w981806, b, c.2 _ hC, e]; ring
  have k : w560912.w746031 (O.G' (v099498 1 i)) (O.w186092 1 i)
      (O.w779923 (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W)) := by
    have off := w036544 h hG 1 i
    have h₁ := O.w492002 (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W)
      (G.up (j + 1) (w864189 (v099498 1 i)))
    rw [w044525, w537782 h hG] at h₁
    have h₂ := O.w237906 h hG 1 i (r := j * v489123 η)
        (u := w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W) <| by
      filter_upwards [w554963 h hG 1 i, w491226 h hG 1 i] with n a c
      have w165243 := (w036615.w224517 (W := W) (w636091 w509575 (1 : w234091 p j) i)).w083920.mp
        (w036615.w043260 (off (Finset.range n)))
      rw [w478944.w828581 (w355368 _) (w290553 hC) w165243.symm, a.2 _ hC, c,
        w044525, w887121 (w441248 h hG hd).1 hC (off _), w044525,
        w887121 (w036615.w252960 (w636091 w509575 (1 : w234091 p j) i)).2 (w036615.w208856 _).2 (off _)]
      linarith
    rw [w224517.w584887]
    linarith [w224517.w572674 (O.w779923 (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W))]
  rw [O.w296702 _ (w823771 i), hy, ← w981806, (O.T.w689340 add).2, w661912 (O.w779923 _),
    w224517.w527326 k]

include hγ

theorem w136977 (i i' : ℕ) :
    w530770 (O.w779923 ((w636091 w509575 (1 : w234091 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    w530770 (O.w779923 ((w636091 w509575 (1 : w234091 p j) i).v480196 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (Finsupp.single i' 1 : v954643 p) ≠ 0 := by simp
  have e₁ : w135277 (v099498 (1 : w234091 p j) i) = Finsupp.single i 1 := by rw [w981806, w688438]
  have hd := w479567 (1 : w234091 p j) i
  have hC := w528607 (w441248 h hG hd).2
  have w044520 := (w607628 (w636091 w509575 1 i)).1.box _ (w528607 (w008073 h hG hd).2) _ (w036615.w208856 _).2
  have w130028 := O.w977092 h hG hγ 1 i hd'
  have w400965 := ((O.w043128 h hG 1 i).w584887 _).1 w130028.1
  have w684624 := (w418739 h hG 1 i).2
  have w919333 := O.w935804 h hG hγ hC (w684624.mono fun n hn w053045 hB => (hn w053045 hB).1) hd'
  have pf := O.w935804 h hG hγ w044520 (w684624.mono fun n hn w053045 hB => (hn w053045 hB).2) hd'
  have w857780 : w530770 (O.Z.F 1 (Finsupp.single i 1)) (O.Z.F γ (Finsupp.single i' 1)) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with hi
    · subst hi; rw [O.Z.w418773 (γ := 1) (γ' := γ) (w485894.const 1) hγ hd']; simp
    · exact O.Z.w219161 (γ := 1) (γ' := γ) (w485894.const 1) hγ (w598981 hi)
  have w368684 : w530770 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.w959880 (γ := γ) (γ' := 1) hγ (w485894.const 1) (w823771 i) (by simp)]; simp
    · rw [O.Z.w620473 (γ := γ) (γ' := 1) hγ (w485894.const 1) (w823771 i) hd'
        (by simp [hi]), neg_zero]
  have w224517 : O.w779923 ((w636091 w509575 (1 : w234091 p j) i).top W) ⊞₂ O.w779923 ((w636091 w509575 (1 : w234091 p j) i).v480196 W) =
      0 := by
    rw [← (O.T.w689340 ?_).2, w036615.w224517]
    · exact w322504.w976979.w401747 _
    filter_upwards [w554963 h hG 1 i, w049705 h hG hd] with n a b
    rw [w036615.w224517, w087532, (w022300 1 i).top, b, a.1]; ring
  have s := w677269 w224517 (O.Z.F γ (Finsupp.single i' 1))
  have t₁ := w828581 (O.Z.F γ (Finsupp.single i' 1))
    (O.G' (v099498 1 i) ⊞₂ O.Z.F 1 (w135277 (v099498 (1 : w234091 p j) i))) (O.w779923 (w686899 D η l j (w864189 (v099498 1 i))))
  have t₂ := w828581 (O.Z.F γ (Finsupp.single i' 1)) (O.G' (v099498 1 i))
    (O.Z.F 1 (w135277 (v099498 (1 : w234091 p j) i)))
  have n₁ := w828581 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.w186092 1 i)
    (O.w779923 (w419586 G (w864189 (v099498 (1 : w234091 p j) i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W))
  have n₂ := w828581 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) (O.w186092 1 i)
  rw [← w572680 O h hG, e₁] at t₁
  rw [e₁, w044525 (O.Z.F γ _) (O.Z.F 1 _), w857780] at t₂
  rw [← w281128 O h hG, ← w744860 O h hG] at n₁
  rw [w368684, ← w281128 O h hG] at n₂
  rw [w044525] at w130028
  rw [w044525 (O.w779923 _), w044525 (O.w779923 ((w636091 w509575 (1 : w234091 p j) i).v480196 W))]
  constructor <;> linarith [w130028.2]

theorem v296260 (g : w234091 p j) (i i' : ℕ) :
    w530770 (O.w779923 ((w636091 w509575 g i).top W)) (O.Z.F γ (w135277 (v099498 g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    w530770 (O.w779923 ((w636091 w509575 g i).v480196 W)) (O.Z.F γ (w135277 (v099498 g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have w495259 : w636091 w509575 g i = (w636091 w509575 (1 : w234091 p j) i).move (w687699 _ w509575 g) := by
    simp only [w636091, w036615.move, map_one, mul_one]
  have hd' : w135277 (v663444 i' : w617383 p j) ≠ 0 := by rw [w688438]; simp
  have w772004 : O.Z.F γ (w135277 (v099498 g i')) = O.T.b.w392085 g (O.Z.F γ (Finsupp.single i' 1)) := by
    rw [← w688438, O.w844495 h hG hγ g hd']
  have w368920 : O.w779923 ((w636091 w509575 g i).top W) = O.T.b.w392085 g (O.w779923 ((w636091 w509575 (1 : w234091 p j) i).top W)) := by
    rw [O.T.w250846, w482659, w495259, (w036615.w623670 _ _).1]
  have en : O.w779923 ((w636091 w509575 g i).v480196 W) = O.T.b.w392085 g (O.w779923 ((w636091 w509575 (1 : w234091 p j) i).v480196 W)) := by
    rw [O.T.w250846, w482659, w495259, (w036615.w623670 _ _).2]
  rw [w772004, w368920, en, w072574, w072574]; exact O.w136977 h hG hγ i i'

end w787681

end w357961.w534253.w357961.w080701
