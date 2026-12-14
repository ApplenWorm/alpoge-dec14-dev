module

public import P.M73221
import P.M91656

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}
variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w151609
theorem w290553 {B : w036615} {x : W.M.F} (hx : B.w662836 x) : w903466.w478944 (B.v480196 W) (B.top W) x :=
  w903466.w478944.symm ((B.w224517.w584887 x).1 (w036615.w626181 hx))

omit [W.IsDense] in
theorem w355368 (B : w036615) : B.v480196 W ⊞₂ B.top W = 0 := (w661912 _ _).trans B.w224517

theorem w900156 {B : w036615} {x x' : W.M.F} (hx : B.w662836 x) (hx' : B.w662836 x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.v480196 W) ⊞₂ (x ⊞₂ B.v480196 W) = B.v480196 W := by
  have w224517 := w355368 (W := W) B
  rw [← w478944.v084743 w224517 (w478944.box w224517 (w290553 hx') (w216329 w224517)) (w290553 hx), w661912 _ x,
    ← w478944.v084743 w224517 (w290553 hx) (w290553 hx'), e, B.w224517, w305512]

variable (h : w478944 p η l) (hG : w767388 D η l j G) (g : w234091 p j) (i : ℕ)
include h hG

theorem w264957 : ∀ᶠ n in atTop, w560912.w746031 ((w636091 w509575 g i).top W) ((w636091 w509575 g i).v480196 W) (w071100 G n) := by
  filter_upwards [w383206 h hG g i] with n hn
  have w224517 := (w636091 w509575 g i).w224517 (W := W)
  rw [hn, w224517.w584887]
  exact w478944.box w224517 (w290553 (w528607 (w891702 h hG (w479567 g i)).2)).symm
    ((w224517.w584887 _).1 (w036615.w043260 (w036544 h hG g i _)))

theorem w554963 : ∀ᶠ n in atTop, w530770 (w071100 G n) ((w636091 w509575 g i).v480196 W) = -(j * v489123 η) ∧
    ∀ x, (w636091 w509575 g i).w662836 x → w530770 (w071100 G n) (x ⊞₂ (w636091 w509575 g i).v480196 W) = w530770 (w071100 G n) x - j * v489123 η := by
  filter_upwards [w264957 h hG g i, w049705 h hG (w479567 g i)] with n hn e
  have par := ((w636091 w509575 g i).w224517.w584887 _).1 hn
  have e' : w530770 (w071100 G n) ((w636091 w509575 g i).v480196 W) = -(j * v489123 η) := by
    rw [(w022300 g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [w478944.w828581 (w355368 _) (w290553 hx) (w903466.w478944.symm par), e', sub_eq_add_neg]⟩

theorem w491226 : ∀ᶠ n in atTop, w530770 (w071100 G n) (w686899 D η l j (w864189 (v099498 g i))) = 0 :=
  (w418739 h hG g i).2.mono fun _ hn => by rw [← w710765 h hG, (hn _ bot_le).1]

theorem w601708 : w419586 G (w864189 (v099498 g i)) ⊞₂ w686899 D η l j (w864189 (v099498 g i)) = (w636091 w509575 g i).top W := by
  rw [(w022300 g i).top, hG.w427619 h (w358161 g i)]

theorem w537782 : w530770 (G.up (j + 1) (w864189 (v099498 g i))) (w686899 D η l j (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) =
    -(j * v489123 η) := by
  have par := w290553 (w528607 (w891702 h hG (w479567 g i)).2)
  rw [w478944.w828581 (w355368 _) (w290553 (w528607 (w441248 h hG (w479567 g i)).2)) par, w044525,
    (hG.w351929 h (w358161 g i)).2.1]
  rw [w903466.w478944, (w022300 g i).top, w044525 _ (w851296 W _),
    (hG.w649889 h j.le_succ).2.2.2.2.1 _ (w358161 g i)] at par
  linarith
end w151609

namespace w787681
variable (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)
open w151609
include h hG

theorem w572680 (g : w234091 p j) (i : ℕ) : O.w779923 ((w636091 w509575 g i).top W) =
    (O.G' (v099498 g i) ⊞₂ O.Z.F 1 (w135277 (v099498 g i))) ⊞₂ O.w779923 (w686899 D η l j (w864189 (v099498 g i))) := by
  have ha := w479567 g i
  rw [← O.w586834 h hG ha, ← w601708 h hG]
  refine (O.T.w689340 ?_).2
  filter_upwards [w049705 h hG ha, w165904 h hG ha, w491226 h hG g i] with n e₁ e₂ e₃
  rw [w601708 h hG, (w022300 g i).top, e₁, e₂, e₃, add_zero]

theorem w744860 (g : w234091 p j) (i : ℕ) : O.w779923 ((w636091 w509575 g i).v480196 W) =
    O.w779923 (w686899 D η l j (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) ⊞₂ O.w779923 (w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) := by
  have ha := w479567 g i
  have hf := w528607 (w008073 h hG ha).2
  have hC := w528607 (w441248 h hG ha).2
  have e := w900156 hf hC (w601708 h hG g i)
  refine (congrArg _ e.symm).trans (O.T.w689340 ?_).2
  filter_upwards [w554963 h hG g i, w165904 h hG ha, w491226 h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem w281128 (i : ℕ) : O.w779923 (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.w186092 1 i := by
  have ha := w479567 (1 : w234091 p j) i
  have hf := w008073 h hG ha
  have hC := w441248 h hG ha
  obtain ⟨-, hN, hon, -⟩ := v387518 ⟨hf.1, w528607 hf.2⟩ ⟨hC.1, w528607 hC.2⟩ (w601708 h hG 1 i)
  have w659517 := w537782 h hG 1 i
  have w951878 : ∀ᶠ n in atTop, w530770 (w071100 G n) (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W) =
      -(j * v489123 η) := by
    filter_upwards [w554963 h hG 1 i, w491226 h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (w528607 hC.2), e₂, zero_sub]
  have w239445 : w096572 D η l G (Finsupp.lapply i) =
      G.up (j + 1) (w864189 (v099498 1 i)) ⊞₂ (w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W) := w909883 h hG i
  generalize w686899 D η l j (w864189 (v099498 1 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W = v at *
  obtain ⟨iso, add⟩ := O.T.w689340 (u := G.up (j + 1) (w864189 (v099498 1 i))) (u' := v) (by
    filter_upwards [w060543 h hG (w823771 i), w615506 h hG ha, w951878] with n e₁ e₂ e₃
    rw [← w239445, e₁, e₂, e₃, add_neg_cancel])
  have w224517 := O.w043128 h hG 1 i
  have h₁ : w530770 (O.w779923 v) (O.G' (v099498 1 i)) = -(j * v489123 η) := by
    rw [w044525, w530770, O.w864227, O.w864227, iso]
    exact w659517
  have h₂ : j * v489123 η ≤ w530770 (O.w779923 v) (O.w186092 1 i) := O.w237906 h hG 1 i (w951878.mono fun n hn => by
    rw [hn, w044525, w887121 hN hon (w036544 h hG 1 i _), zero_sub, neg_neg])
  have par : w903466.w478944 (O.G' (v099498 1 i)) (O.w186092 1 i) (O.w779923 v) := le_antisymm (w224517.w572674 _) (by linarith)
  rw [O.w296702 _ (w823771 i), w239445, add, w661912 _ (O.T.w779923.w392085 v)]
  exact (w478944.v193183 w224517 par).symm

include hγ
theorem w136977 (i i' : ℕ) :
    w530770 (O.w779923 ((w636091 w509575 (1 : w234091 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    w530770 (O.w779923 ((w636091 w509575 (1 : w234091 p j) i).v480196 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := w479567 (1 : w234091 p j) i
  have hd : (Finsupp.single i' 1 : v954643 p) ≠ 0 := by simp
  have one : w485894 p 1 := w485894.const 1
  have w775305 := (w418739 h hG 1 i).2
  have w772004 : w530770 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (w135277 (v099498 (1 : w234091 p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [w981806, w688438]
    split_ifs with e
    · simp [e, O.Z.w418773 hγ one hd]
    · exact O.Z.w219161 hγ one (w598981 (Ne.symm e))
  have w239445 : w530770 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.w959880 hγ one (w823771 i) (by simp [e])]
      simp
    · rw [O.Z.w620473 hγ one (w823771 i) hd (by simp [e]), neg_zero]
  have w659517 := ((O.w223809 h hG ha).w740982 hγ).1 _ hd
  have w369236 := (O.w977092 h hG hγ 1 i hd).2
  have w919333 := O.w935804 h hG hγ (w528607 (w441248 h hG ha).2) (w775305.mono fun _ hn w053045 hB => (hn w053045 hB).1) hd
  have pf := O.w935804 h hG hγ ((w607628 _).1.box _ (w528607 (w008073 h hG ha).2) _ (w036615.w208856 _).2)
    (w775305.mono fun _ hn w053045 hB => (hn w053045 hB).2) hd
  have le := (O.T.w762379 (w636091 w509575 (1 : w234091 p j) i).w224517 (w264957 h hG 1 i)).1.w572674 (O.Z.F γ (Finsupp.single i' 1))
  have top := O.w572680 h hG 1 i
  have neg := O.w744860 h hG 1 i
  rw [O.w281128 h hG] at neg
  rw [w044525] at w659517 w369236
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := w828581 z (O.G' (v099498 1 i)) (O.Z.F 1 (w135277 (v099498 (1 : w234091 p j) i)))
  have t₂ := (w828581 z _ _).trans_eq (congrArg (w530770 z) top.symm)
  have n₁ := w828581 z (O.Z.H 1 (Finsupp.lapply i)) (O.w186092 1 i)
  have n₂ := (w828581 z _ _).trans_eq (congrArg (w530770 z) neg.symm)
  rw [w044525 _ z, w044525 _ z]
  constructor <;> linarith

theorem v296260 (g : w234091 p j) (i i' : ℕ) :
    w530770 (O.w779923 ((w636091 w509575 g i).top W)) (O.Z.F γ (w135277 (v099498 g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    w530770 (O.w779923 ((w636091 w509575 g i).v480196 W)) (O.Z.F γ (w135277 (v099498 g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have w683382 : w636091 w509575 g i = (w636091 w509575 (1 : w234091 p j) i).move (w687699 _ w509575 g) := by simp [w636091, w036615.move]
  obtain ⟨top, neg⟩ := w036615.w623670 (W := W) (w687699 _ w509575 g) (w636091 w509575 (1 : w234091 p j) i)
  have act := O.w844495 h hG hγ g (w479567 1 i')
  rw [w981806, w688438] at act
  rw [w683382, top, neg, ← w482659, ← w482659, w779923, w779923, ← O.T.w250846, ← O.T.w250846, ← act, w072574, w072574]
  exact O.w136977 h hG hγ i i'
end w787681

end w357961.w080701
