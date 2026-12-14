module

public import P.M62245
import P.M91656

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w151609
variable {M : w322504.{0} (w702044 p)} {Γ : Type} [Group Γ] (a : w696799 Γ M) (g : Γ)

theorem w072574 (x y : M.F) : w530770 (a.w392085 g x) (a.w392085 g y) = w530770 x y := w314965 _ _ x y

theorem w943272 : w123835 {x : M.F × M.F | a.w392085 g x.1 = x.2} where
  zero := w608777 _ _
  smul := by
    rintro c x _ (rfl : a.w392085 g x = _)
    exact w919229 _ _ c x
  box := by
    rintro x _ y _ (rfl : a.w392085 g x = _) (rfl : a.w392085 g y = _)
    exact w127528 _ _ x y
  closed := isClosed_eq ((w673103 (a.hom g) (a.w553964 g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((w761758 p _ _ _ (a.hom g) (a.w553964 g Unit)).symm.trans (w771558 p _ _ _ _ fun v w573381 => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 w573381
    rw [Function.leftInverse_invFun (v343061 p).injective v]
    exact hz v hv'

end w151609

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w787681
variable (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)
open w151609
include h hG

theorem w855632 (g : w234091 p j) {c : w921064 p} (hc : ∀ a, c.1 (w135277 a) = w135277 (g.1 a)) {d : v954643 p} (hd : d ≠ 0) :
    O.T.b.w392085 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, w332852 G (Submodule.span (ZMod p) {c.1 d}) n =
      (w596133 W j).w392085 g (w332852 G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [w666990.w902114 g, w186072 d] with n hn hB
    rw [w482659, w054338 h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.w955081 d hd, O.w955081 _ (by simpa using hd), O.T.w125144 g _ (w495519 h hG d), O.T.w321749 (w495519 h hG _) e]

theorem w472555 {g : w234091 p j} {i : ℕ} (hg : w666990.w231743 g i) {φ : w042895 p} (hφ : w736061 p φ) (hi : w910661 p i φ) :
    O.T.b.w392085 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := w040060 h hG hφ hi
  rw [O.w296702 φ hφ, O.T.w250846, w482659, on _ _ (w480470 w509575 w176721 hg) hI.symm]

theorem w542042 (g : w234091 p j) (i : ℕ) {d : v954643 p} (hd : d ≠ 0) : 0 ≤ w530770 (O.w186092 g i) (O.Z.F 1 d) := by
  have hG' := w891702 h hG (w479567 g i)
  have w043592 := w170332 h hG (w479567 g i)
  have w928351 : w225675 (O.w186092 g i) ^ 2 = j * v489123 η := by rw [(w098175 (O.w043128 h hG g i)).1, O.w864227, w043592]
  have w824006 := O.w518298 h hG hd
  have pos : 0 ≤ Real.log p + j * v489123 η := by rw [← w928351, ← w824006]; positivity
  have le : dist (O.w186092 g i) (O.Z.F 1 d) ≤ √(Real.log p + j * v489123 η) := by
    rw [O.w955081 d hd]
    refine O.T.w773631 (w275263 h hG g i) (w495519 h hG d) ?_
    filter_upwards [w383206 h hG g i, w186072 d, w666990.w902114 g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := w810805 h hG n
    rw [w206583, hV, w909958, w043592, w887121 hG'.1 (w528607 hG'.2) (w036544 h hG g i _)] at e₁
    have e₂ := w667358 (w332852 G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (w864189 (v099498 g k))
    rw [Finset.sum_congr rfl fun k hk => w145789 h hG hB (w479567 g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), w044525] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [v758105, w210678 h hG hd hB, w151294]
    rw [w151294] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [v758105, w928351, w824006] at this
  linarith

include hγ
theorem w844495 (g : w234091 p j) {a : w617383 p j} (ha : w135277 a ≠ 0) :
    O.T.b.w392085 g (O.Z.F γ (w135277 a)) = O.Z.F γ (w135277 (g.1 a)) := by
  obtain ⟨c, hc⟩ := w841282 g
  obtain ⟨i, hi⟩ := (w666990.w902114 g).exists
  rw [← hc]
  refine (O.Z.w158826 O.Z (w943272 O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.w855632 h hG g hc (w359419 hd)
  · rw [w575386 hi hc hφ']
    exact O.w472555 h hG hi hφ hφ'

theorem w111743 {i : ℕ} {u : W.M.F} (hu : w964890 (w490805 (p ^ (j + 1)) w509575 i) u)
    (hz : ∀ d, ¬ w509259 p i d → ∀ᶠ n in atTop, w530770 (w071100 G n) u ≤ w530770 (w332852 G (Submodule.span (ZMod p) {d}) n) u)
    {d : v954643 p} (hd : d ≠ 0) : 0 ≤ w530770 (O.Z.F γ d) (O.w779923 u) := by
  rw [w044525]
  refine (O.Z.v439092 (w932540 O.T.mass (O.w779923 u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.w358145 h hG (w359419 hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := w040060 h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.w296702 φ hφ, w044525]
    exact (w450247 hI.symm (w231025 h hG hφ).1 on hu).ge.trans (O.w492002 _ _)

theorem v585129 {i : ℕ} {u : W.M.F} (hu : v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 i)) u) {d : v954643 p} (hd : d ≠ 0) :
    0 ≤ w530770 (O.Z.F γ d) (O.w779923 u) := by
  refine O.w111743 h hG hγ (hu.w658189 (w866709 _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := w447268 (j := j) d
  obtain ⟨g, rfl, hg⟩ := w185914 hd
  exact (w617455 h hG (w630669 hg hu)).mono fun _ hn => hn.1.ge

theorem w935804 {g : w234091 p j} {i : ℕ} {u : W.M.F} (hu : (w636091 w509575 g i).w662836 u)
    (hz : ∀ᶠ n in atTop, ∀ w053045 ≤ w691908 p n, w530770 (w332852 G w053045 n) u = 0) {d : v954643 p} (hd : d ≠ 0) :
    0 ≤ w530770 (O.Z.F γ d) (O.w779923 u) := by
  obtain ⟨n, hn, hi⟩ := ((w666990.w902114 g).and (eventually_gt_atTop i)).exists
  refine O.w111743 h hG hγ (w644083 hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, w186072 d] with m hm hB
  rw [← w710765 h hG, hm _ hB, hm _ bot_le]

theorem w977092 (g : w234091 p j) (i : ℕ) {d : v954643 p} (hd : d ≠ 0) :
    w560912.w746031 (O.G' (v099498 g i)) (O.w186092 g i) (O.Z.F γ d) ∧ w530770 (O.w186092 g i) (O.Z.F γ d) = 0 := by
  obtain ⟨w224517, off⟩ := O.w258524 h hG g i
  obtain ⟨n, hn, hi⟩ := ((w666990.w902114 g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ w530770 (O.w186092 g i) (O.Z.F γ d) := by
    refine (O.Z.v439092 (w932540 O.T.mass (O.w186092 g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.w542042 h hG g i (w359419 hd)
    · obtain ⟨I, hI, on⟩ := w040060 h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (w083884 hn hi hI on)
      rw [w224517.w584887, w044525, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.w296702 φ hφ, w044525]
      exact k.ge
  have h₂ := ((O.w223809 h hG (w479567 g i)).w740982 hγ).1 d hd
  have h₃ := w224517.w572674 (O.Z.F γ d)
  rw [w224517.w584887]
  rw [w044525] at h₁ h₂
  rw [w044525 (O.w186092 g i)]
  constructor <;> linarith
end w787681

end w357961.w080701
