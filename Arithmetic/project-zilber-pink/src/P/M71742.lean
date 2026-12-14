module

public import P.M69292

import P.M31861

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w932540 w015067 w717349 w127528 w314965 w673103)
export _root_.w357961.w080701 (w919229 w608777)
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

namespace w151609

variable {M : w322504.{0} (w702044 p)} {Γ : Type} [Group Γ] (a : w696799 Γ M) (g : Γ)

theorem w072574 (x y : M.F) : w530770 (a.w392085 g x) (a.w392085 g y) = w530770 x y := w314965 _ _ x y

theorem w943272 : w123835 {x : M.F × M.F | a.w392085 g x.1 = x.2} := by
  refine ⟨w608777 _ _, fun c x x' (hx : a.w392085 g x = x') => hx ▸ w919229 _ _ c x,
    fun x x' y y' (hx : a.w392085 g x = x') (hy : a.w392085 g y = y') => hx ▸ hy ▸ w127528 _ _ x y,
    isClosed_eq ((w673103 _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz => (w761758 p _ _ _ (a.hom g) (a.w553964 g Unit)).symm.trans
      (w771558 p _ _ _ _ fun v w573381 => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
  rw [Function.leftInverse_invFun (v343061 p).injective]
  exact hz w hw

end w151609

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w787681

variable (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : w485894 p γ)

open w151609

include h hG

theorem w855632 (g : w234091 p j) {c : w921064 p} (hc : ∀ a, c.1 (w135277 a) = w135277 (g.1 a)) {d : v954643 p}
    (hd : d ≠ 0) :
    O.T.b.w392085 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 => hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.w955081 _ hd, O.w955081 _ hcd, O.T.w125144 g _ (w495519 h hG d)]
  refine (O.T.w321749 (w495519 h hG (c.1 d)) ?_).symm
  filter_upwards [w666990.w902114 g, w186072 d] with n hn hB
  rw [w482659, w054338 h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r => by rw [← map_smul, c.1.injective.eq_iff]

theorem w472555 {g : w234091 p j} {i : ℕ} (hg : w666990.w231743 g i) {φ : w042895 p} (hφ : w736061 p φ)
    (hi : w910661 p i φ) : O.T.b.w392085 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, hy⟩ := w040060 h hG hφ hi
  rw [O.w296702 φ hφ, O.T.w250846, w482659, hy _ _ (w480470 w509575 w176721 hg) hI.symm]

theorem w542042 (g : w234091 p j) (i : ℕ) {d : v954643 p} (hd : d ≠ 0) :
    0 ≤ w530770 (O.w186092 g i) (O.Z.F 1 d) := by
  have w498175 := w891702 h hG (w479567 g i)
  have hw := w170332 h hG (w479567 g i)
  have key : ∀ᶠ n in atTop, dist (w151294 G g ((Finset.range n).erase i)) (w071100 G n) = √(j * v489123 η) ∧
      dist (w151294 G g ((Finset.range n).erase i)) (w332852 G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * v489123 η) := by
    filter_upwards [w383206 h hG g i, w666990.w902114 g, eventually_gt_atTop i,
      w186072 d] with n hV hn hi hB
    set x := w151294 G g ((Finset.range n).erase i)
    have h0 : w530770 (G.up (j + 1) (w864189 (v099498 g i))) x = 0 := w887121 w498175.1 (w528607 w498175.2) (w036544 h hG g i _)
    have hxx : w225675 x ^ 2 = n * (j * v489123 η) - j * v489123 η := by
      have w528567 := w810805 h hG (G := G) n; rw [w206583, hV, w909958, h0, hw] at w528567; linarith
    have hxV : w530770 x (w071100 G n) = w225675 x ^ 2 := by
      rw [hV, (w717349 (G.up (j + 1) (w864189 (v099498 g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, w044525, h0, w206583, zero_add]
    have hsum : (n - 1 : ℝ) * (j * v489123 η) ≤ w530770 (w332852 G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (w667358 _ _ _)
      rw [Finset.sum_congr rfl fun l hl => w145789 h hG hB (w479567 g l)
        (hn.2 l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [v758105, hxx, w210678 h hG hd hB, w044525]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, v758105, hxV, ← w206583 (w071100 G n), w810805 h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * v489123 η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.w186092 g i) _ ≤ _ from O.w955081 d hd ▸
    O.T.w773631 (w275263 h hG g i) (w495519 h hG d) (key.mono fun _ hn => hn.2)) 2
  rw [v758105, show w225675 (O.w186092 g i) = _ from O.T.w977907 (w275263 h hG g i)
    (key.mono fun _ hn => hn.1), O.w518298 h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith

include hγ

theorem w844495 (g : w234091 p j) {a : w617383 p j} (ha : w135277 a ≠ 0) :
    O.T.b.w392085 g (O.Z.F γ (w135277 a)) = O.Z.F γ (w135277 (g.1 a)) := by
  obtain ⟨c, hc⟩ := w841282 g
  obtain ⟨n, hn⟩ := (w666990.w902114 g).exists
  have hcone := O.Z.w158826 O.Z (w943272 O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (w135277 a) ha
  · exact fun d hd => O.w855632 h hG g hc (by rintro rfl; exact hd (by simp [w509259]))
  · intro φ hφ w257393
    show O.T.b.w392085 g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    rw [w575386 hn hc w257393]
    exact O.w472555 h hG hn hφ w257393

theorem w111743 {i : ℕ} {u : W.M.F} (hu : w964890 (w490805 (p ^ (j + 1)) w509575 i) u)
    (hz : ∀ d, ¬ w509259 p i d → ∀ᶠ n in atTop,
      w530770 (w071100 G n) u ≤ w530770 (w332852 G (Submodule.span (ZMod p) {d}) n) u)
    {d : v954643 p} (hd : d ≠ 0) : 0 ≤ w530770 (O.Z.F γ d) (O.w779923 u) := by
  have hcone := O.Z.v439092 (w932540 O.T.mass (O.w779923 u)) i ?_ ?_ hγ
  · rw [w044525]; exact hcone.1 d hd
  · exact fun d' hd' =>
      O.w358145 h hG (by rintro rfl; exact hd' (by simp [w509259])) (hz d' hd')
  · intro φ hφ w257393
    show 0 ≤ w530770 (O.w779923 u) (O.Z.H 1 φ)
    rw [O.w296702 φ hφ]
    obtain ⟨I, hdisj, w372514⟩ := w040060 h hG hφ w257393
    have h0 : w530770 u (w096572 D η l G φ) = 0 :=
      (w044525 _ _).trans (w450247 hdisj.symm (w231025 h hG hφ).1 w372514 hu)
    exact h0 ▸ O.w492002 u (w096572 D η l G φ)

theorem v585129 {i : ℕ} {u : W.M.F} (hu : v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 i)) u) {d : v954643 p}
    (hd : d ≠ 0) :
    0 ≤ w530770 (O.Z.F γ d) (O.w779923 u) := by
  refine O.w111743 h hG hγ (hu.w658189 (w866709 _)) (fun d' hd' => ?_) hd
  obtain ⟨a, rfl⟩ := w447268 (j := j) d'
  obtain ⟨g, hga, w800715⟩ := w185914 hd'
  filter_upwards [w617455 h hG (w630669 w800715 hu)] with n hn
  exact hga ▸ hn.1.ge

theorem w935804 {g : w234091 p j} {i : ℕ} {u : W.M.F} (hu : (w636091 w509575 g i).w662836 u)
    (hz : ∀ᶠ n in atTop, ∀ w053045 ≤ w691908 p n, w530770 (w332852 G w053045 n) u = 0) {d : v954643 p} (hd : d ≠ 0) :
    0 ≤ w530770 (O.Z.F γ d) (O.w779923 u) := by
  obtain ⟨n, hn, hi⟩ := ((w666990.w902114 g).and (eventually_gt_atTop i)).exists
  refine O.w111743 h hG hγ (w644083 hn hi hu) (fun d' _ => ?_) hd
  filter_upwards [hz, w186072 d'] with m hm hB
  rw [← w710765 h hG, hm _ bot_le, hm _ hB]

theorem w977092 (g : w234091 p j) (i : ℕ) {d : v954643 p} (hd : d ≠ 0) :
    w560912.w746031 (O.G' (v099498 g i)) (O.w186092 g i) (O.Z.F γ d) ∧ w530770 (O.w186092 g i) (O.Z.F γ d) = 0 := by
  obtain ⟨w339905, hoff⟩ := O.w258524 h hG g i
  have w847363 := O.w223809 h hG (w479567 g i)
  obtain ⟨n, hn, w660186⟩ := ((w666990.w902114 g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.v439092 (w015067 O.T.mass w339905) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (w847363.w740982 hγ).1 d hd
    rw [w044525] at h0 ⊢
    linarith [(w339905.w584887 _).1 (hcone.1 d hd)]
  · intro d' hd'
    have w579870 : d' ≠ 0 := by rintro rfl; exact hd' (by simp [w509259])
    have h0 := (w847363.w740982 w191077.w735187).1 d' w579870
    have h1 := O.w542042 h hG g i w579870
    rw [w044525] at h0 h1
    exact (w339905.w584887 _).2 (by linarith [w339905.w572674 (O.Z.F 1 d')])
  · intro φ hφ w257393
    show w560912.w746031 (O.G' (v099498 g i)) (O.w186092 g i) (O.Z.H 1 φ)
    rw [O.w296702 φ hφ]
    obtain ⟨I, hdisj, w372514⟩ := w040060 h hG hφ w257393
    exact (hoff _ (w083884 hn w660186 hdisj w372514)).1

end w787681

end w357961.w534253.w357961.w080701
