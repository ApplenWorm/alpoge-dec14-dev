module

public import P.M80799
import P.M31861

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w887121 w312722)
end w357961.w534253.w357961.w080701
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

namespace w787681
variable (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : w485894 p γ)
open w151609

private theorem w772878 (x y : W.M.F) : w530770 (x ⊞₂ y) x = w225675 x ^ 2 + w530770 x y := by
  rw [w044525, w530770, w909958, w809199]; ring
omit [W.IsDense] in
theorem w864227 (u : W.M.F) : w225675 (O.w779923 u) = w225675 u :=
  O.T.w779923.w785356 u
omit [W.IsDense] in
theorem w492002 (u u' : W.M.F) : w530770 u u' ≤ w530770 (O.w779923 u) (O.w779923 u') :=
  O.T.w779923.w572674 u u'
include h hG
theorem w358145 {d : v954643 p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, w530770 (w071100 G n) u ≤ w530770 (w332852 G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ w530770 (O.w779923 u) (O.Z.F 1 d) := by
  rw [w044525, O.w955081 d hd]
  exact O.T.w577069 (w495519 h hG d) u (hu.mono fun n hn => sub_nonneg.2 hn)
theorem w518298 {d : v954643 p} (hd : d ≠ 0) : w225675 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.w955081 d hd, O.T.w977907 (w495519 h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [w186072 d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, v758105, w210678 h hG hd hn, ← w206583, w810805 h hG n, w044525,
    w110241 h hG hn]
  ring_nf
theorem w023170 : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.w418773 (w485894.const 1) (w485894.const 1) (w479567 (1 : w234091 p j) 0)
  erw [w206583, O.w518298 h hG (w479567 _ 0)] at e
  simp [e, Measure.real]
theorem w223809 {a : w617383 p j} (ha : w135277 a ≠ 0) : O.Z.w543273 (O.G' a) := by
  refine O.Z.w095315 (fun d hd => O.w358145 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [w615506 h hG ha, w186072 d, w571722 a] with n e hn hs
    exact (e.trans (w145789 h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (w571722 a))
  have hs := (hn n le_rfl).2
  obtain ⟨w224517, -, -, -, w130028⟩ := w521168 h hG (w703576.w008213 n)
  have := (w224517.w584887 _).1 (w130028 a ha hs)
  rw [w385731, w044525 _ (w332852 G _ n), w145789 h hG le_rfl ha hs] at this
  rw [O.w296702 φ hφ, w602559 h hG hφ fun i hi => (hn i hi).1, w135317]
  refine le_trans ?_ ((w828581 _ _ _).trans (O.w492002 _ _))
  rw [w044525, w145789 h hG inf_le_right ha hs]
  linarith
theorem w738047 {y : W.M.F} (hy : w636820 p j y) : O.Z.w543273 (O.w779923 y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have w231040 : ∀ n, Disjoint (w490805 (p ^ (j + 1)) w509575 n) I := fun n =>
    Finset.disjoint_left.2 (by simp [w490805, hoff])
  refine O.Z.w095315 (fun d hd => O.w358145 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [w186072 d] with n hn
    rw [← w710765 h hG,
      w450247 (w231040 n) (w386418 h hG bot_le).1 (w703576.w703288 h hG bot_le) hI,
      w450247 (w231040 n) (w386418 h hG hn).1 (w703576.w703288 h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.w296702 φ hφ, w044525]
  exact (w450247 (w231040 d₀) (w231025 h hG hφ).1 ((w231025 h hG hφ).2 _ fun i hi =>
    hd₀ i (by simpa using hi)) hI).ge.trans (O.w492002 _ _)
theorem w043128 (g : w234091 p j) (i : ℕ) : w560912.w880964 (O.G' (v099498 g i)) (O.w186092 g i) := by
  have hV := w383206 h hG g i
  have w158012 : w668408 (w071100 G) fun n => w151294 G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (w864189 (v099498 g i)) :=
    (w312722 (w071100 G) 0).congr (hV.mono fun n hn => by rw [w305512, hn, w661912])
  rw [w560912.w880964, w186092, w661912, O.T.w214741 (w275263 h hG g i) w158012 (hV.mono fun n hn => by
    rw [w661912, hn, w206583, w909958, w772878, w661912, w772878, w044525]; ring),
    ← O.T.w890511]
  exact O.T.w321749 w158012 (hV.mono fun n hn => (w661912 _ _).trans hn.symm)
theorem w237906 (g : w234091 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ w530770 (w151294 G g ((Finset.range n).erase i)) u - w530770 (w071100 G n) u) :
    r ≤ w530770 (O.w779923 u) (O.w186092 g i) := by
  rw [w044525, w186092]
  exact O.T.w577069 (w275263 h hG g i) u hu
theorem w258524 (g : w234091 p j) (i : ℕ) : w560912.w880964 (O.G' (v099498 g i)) (O.w186092 g i) ∧
    ∀ u, (w636091 w509575 g i).w932892 W u →
      w560912.w746031 (O.G' (v099498 g i)) (O.w186092 g i) (O.w779923 u) ∧ w530770 (O.G' (v099498 g i)) (O.w779923 u) = 0 := by
  have w224517 := O.w043128 h hG g i
  refine ⟨w224517, fun u hu => ?_⟩
  have w075897 := w891702 h hG (w479567 g i)
  have h₁ := (w887121 w075897.1 (w528607 w075897.2) hu).ge.trans (O.w492002 _ u)
  have h₂ := O.w237906 h hG g i ((w617455 h hG hu).mono fun n hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := w224517.w572674 (O.w779923 u)
  rw [w044525] at h₃
  exact ⟨(w224517.w584887 _).2 (by rw [w044525]; linarith), by linarith⟩
theorem w586834 {a : w617383 p j} (ha : w135277 a ≠ 0) : O.w779923 (w419586 G (w864189 a)) = O.G' a ⊞₂ O.Z.F 1 (w135277 a) := by
  obtain ⟨g, rfl⟩ := w080288 ha
  have key : ∀ᶠ n in atTop, w419586 G (w864189 (v099498 g 0)) ⊞₂ w071100 G n =
      w332852 G (Submodule.span (ZMod p) {w135277 (v099498 g 0)}) n ⊞₂ G.up (j + 1) (w864189 (v099498 g 0)) := by
    filter_upwards [w694488 h hG g, w666990.w902114 g, eventually_gt_atTop 0] with n hV hg h0
    have w918091 := Finset.mem_range.2 h0
    erw [w573309 h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, w703576.w090382,
      hV.2, w151294,
      w661912, (w703576.w782485 (w703576.w618105 g _)
        (fun k _ => w703576.w296547 h hG (c := False) (w703576.w142250 g k)) w918091
        (w703576.w072898 h hG (c' := True) (w703576.w142250 g 0))).2,
      (w703576.w782485 (w703576.w618105 g _)
        (fun k _ => w703576.w296547 h hG (c := k ∈ ({0} : Finset ℕ))
          (w703576.w142250 g k)) w918091
        (w703576.w072898 h hG (c' := False) (w703576.w142250 g 0))).2]
    exact w660159 fun k _ => by split_ifs <;> simp_all [w703576.v749107, w661912]
  have e := O.T.w214741 (w495519 h hG (w135277 (v099498 g 0))) ((w312722 _ _).congr key) (by
    filter_upwards [key, w186072 (w135277 (v099498 g 0)), w165904 h hG ha, w615506 h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, w661912 _ (w071100 G n), w044525, w772878, ← w206583, w810805 h hG n, e₁,
      w110241 h hG hB, e₂])
  rw [O.w955081 _ ha, w661912, e, ← O.T.w321749 (w312722 _ _) key]
  exact O.T.w654159 _
end w787681

end w357961.w534253.w357961.w080701
