module

public import P.M52157
import P.M91656

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}
variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w787681
variable (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)
open w151609

omit [W.IsDense] in
theorem w864227 (u : W.M.F) : w225675 (O.w779923 u) = w225675 u := (w560912.w023146 _ _ _ u u).2
omit [W.IsDense] in
theorem w492002 (u u' : W.M.F) : w530770 u u' ≤ w530770 (O.w779923 u) (O.w779923 u') := (w560912.w023146 _ _ _ u u').1

include h hG
theorem w358145 {d : v954643 p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, w530770 (w071100 G n) u ≤ w530770 (w332852 G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ w530770 (O.w779923 u) (O.Z.F 1 d) := by
  rw [O.w955081 d hd, w044525]
  exact O.T.w577069 (w495519 h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem w518298 {d : v954643 p} (hd : d ≠ 0) : w225675 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.w955081 d hd, O.T.w977907 (w495519 h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [w186072 d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, v758105, w210678 h hG hd hn, ← w206583, w810805 h hG, w044525, w110241 h hG hn]
  congr 1
  ring

theorem w023170 : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : v954643 p) ≠ 0 := by simp
  have := O.Z.w418773 (γ := 1) (γ' := 1) (w485894.const 1) (w485894.const 1) hd
  rw [w206583, O.w518298 h hG hd] at this
  simp [this]

theorem w223809 {a : w617383 p j} (ha : w135277 a ≠ 0) : O.Z.w543273 (O.G' a) := by
  refine O.Z.w095315 (fun d hd => O.w358145 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [w186072 d, w571722 a, w615506 h hG ha] with n hn ha' e
    rw [e, w145789 h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((w736061.v142046 hφ).and (w571722 a)).exists
    have one : w666990.w231743 (1 : w234091 p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨w224517, -, -, -, w990904⟩ := w521168 h hG one
    have e := (w224517.w584887 _).1 (w990904 a ha ha')
    have e₁ : w530770 (G.up (j + 1) (w864189 a)) (w385731 G n) = j * v489123 η := by rw [w044525, w385731, w145789 h hG le_rfl ha ha']
    have e₂ : w530770 (G.up (j + 1) (w864189 a)) (w332852 G (LinearMap.ker φ ⊓ w691908 p n) n) = j * v489123 η := by
      rw [w044525, w145789 h hG inf_le_right ha ha']
    rw [O.w296702 φ hφ, w602559 h hG hφ hn]
    refine le_trans (le_trans ?_ (w828581 _ _ _)) (O.w492002 _ _)
    linarith

theorem w738047 {y : W.M.F} (hy : w636820 p j y) : O.Z.w543273 (O.w779923 y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have w821279 : ∀ s : Finset ℕ, Disjoint (s.image fun i => v558972 (p ^ (j + 1)) (w509575 i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ w053045 ≤ w691908 p n, w530770 (w332852 G w053045 n) y = 0 := fun n w053045 hB =>
    w450247 (w821279 _) (w386418 h hG hB).1 ((w386418 h hG hB).2.1.w658189 (w866709 _)) hI
  refine O.Z.w095315 (fun d hd => O.w358145 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [w186072 d] with n hn
    rw [← w710765 h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (w736061.v142046 hφ).exists
    have on := (w231025 h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.w296702 φ hφ, w044525]
    exact (w450247 (w821279 _) (w231025 h hG hφ).1 on hI).ge.trans (O.w492002 _ _)

theorem w043128 (g : w234091 p j) (i : ℕ) : w560912.w880964 (O.G' (v099498 g i)) (O.w186092 g i) := by
  have hG' := w891702 h hG (w479567 g i)
  have w201852 : w668408 (w071100 G) (w071100 G) := (w312722 (w071100 G) 0).congr (Eventually.of_forall fun _ => w305512 _)
  have e : ∀ᶠ n in atTop, w071100 G n = w151294 G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (w864189 (v099498 g i)) :=
    (w383206 h hG g i).mono fun _ hn => hn.trans (w661912 _ _)
  rw [w560912.w880964, w661912, w186092, O.T.w214741 (w275263 h hG g i) (w201852.congr e), ← O.T.w321749 w201852 e,
    O.T.w890511]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (w717349 (w151294 G g ((Finset.range n).erase i)) (G.up (j + 1) (w864189 (v099498 g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem w237906 (g : w234091 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ w530770 (w151294 G g ((Finset.range n).erase i)) u - w530770 (w071100 G n) u) :
    r ≤ w530770 (O.w779923 u) (O.w186092 g i) := by
  rw [w044525]
  exact O.T.w577069 (w275263 h hG g i) u hu

theorem w258524 (g : w234091 p j) (i : ℕ) : w560912.w880964 (O.G' (v099498 g i)) (O.w186092 g i) ∧
    ∀ u, (w636091 w509575 g i).w932892 W u → w560912.w746031 (O.G' (v099498 g i)) (O.w186092 g i) (O.w779923 u) ∧ w530770 (O.G' (v099498 g i)) (O.w779923 u) = 0 := by
  have w224517 := O.w043128 h hG g i
  refine ⟨w224517, fun u hu => ?_⟩
  have hG' := w891702 h hG (w479567 g i)
  have h₁ : 0 ≤ w530770 (O.G' (v099498 g i)) (O.w779923 u) := (w887121 hG'.1 (w528607 hG'.2) hu).ge.trans (O.w492002 _ _)
  have h₂ := O.w237906 h hG g i ((w617455 h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := w224517.w572674 (O.w779923 u)
  rw [w224517.w584887, w044525 (O.G' _)] at *
  constructor <;> linarith

theorem w586834 {a : w617383 p j} (ha : w135277 a ≠ 0) : O.w779923 (w419586 G (w864189 a)) = O.G' a ⊞₂ O.Z.F 1 (w135277 a) := by
  have e : ∀ᶠ n in atTop, w419586 G (w864189 a) ⊞₂ w071100 G n =
      w332852 G (Submodule.span (ZMod p) {w135277 a}) n ⊞₂ G.up (j + 1) (w864189 a) :=
    (w571722 a).mono fun _ => w743419 h hG ha
  rw [w661912, O.w955081 _ ha, O.T.w214741 (w495519 h hG _) ((w312722 _ _).congr e), ← O.T.w321749 (w312722 _ _) e,
    ← O.T.w654159]
  filter_upwards [e, w165904 h hG ha, w615506 h hG ha, w186072 (w135277 a)] with n hn hf hG' hB
  rw [← hn, hG', w110241 h hG hB, (w717349 (w419586 G (w864189 a)) (w071100 G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, w810805 h hG, add_comm]
end w787681

end w357961.w080701
