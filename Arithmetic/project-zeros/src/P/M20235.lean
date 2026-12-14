module
public import P.M08298
import P.M26407
import P.M88747
import P.M28661
import P.M68071
import P.M31879
import P.M30734
import P.M94947
import P.M10674
import P.M17602

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w241133

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

private theorem w286981 {Γ : Type} (X : w131897 → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    w831599 X (K • z) = K • w831599 X z := by
  have hc := w140289 (X := w.A.M.F) X
  have hp := w304560 hc.1 hc.2 z
  refine w894829.w340780 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [w126598, w126598]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [w889675, w335579, show w831599 X z = v767560.proj {y | v050344 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

private theorem w847375 {Γ : Type} [Fintype Γ] {X : w131897 → Γ} (hX : w369767 X) {v : w.A.M.F}
    (w573381 : v050344 X v) (K : ℝ≥0) :
    v036057 w.A.tow058570 K (K • v) = K • v036057 w.A.tow058570 1 v := by
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have w284176 : v050344 X (K • v) := (w140289 X).1.smul K _ w573381
  rw [w705388 hB w284176 K, w705388 hB w573381 1, one_smul, ← w658576, w286981]

private theorem w061283 {Γ : Type} [Fintype Γ] {X : w131897 → Γ} {B : w036615} (hB : B.Is X) {u : w.A.M.F}
    (hu : v050344 X u) : w530770 u (B.v480196 w.A.tow058570) = -w530770 u (w851296 w.A.tow058570 X) := by
  have hk := w036615.w626181 (W := w.A.tow058570) (w352282.w576648 hB hu)
  have h := (w560912.w880964.w584887 (w036615.w224517 (W := w.A.tow058570) B) u).1 hk
  rw [w036615.Is.top hB] at h
  linarith

theorem w729195 {Γ : Type} [Fintype Γ] (u v : w889322 w Γ) (K : ℝ≥0) {δ₃ w009972 : ℝ}
    (h₃ : v477383.w117493 (v477383.w145985 1 v) ≤ δ₃)
    (h₄ : ∀ X : w131897 → Γ, w369767 X → w530770 (u.Y X) (w851296 w.A.tow058570 X) - w009972 ≤ w530770 (u.Y X) (v.Y X)) :
    v477383.w623087 (v477383.w145985 K (v477383.add (v.smul K) u)) u
      (√(2 * K * w009972 + 2 * K * δ₃ * v477383.w117493 u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  intro X hX
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have hu : v050344 X (u.Y X) := u.fix X hX
  have w573381 : v050344 X (v.Y X) := v.fix X hX
  have w284176 : v050344 X (K • v.Y X) := (w140289 X).1.smul K _ w573381
  have hy : v050344 X (K • v.Y X ⊞₂ u.Y X) := (w140289 X).1.box _ w284176 _ hu
  show dist (v036057 w.A.tow058570 K (K • v.Y X ⊞₂ u.Y X)) (u.Y X) ≤ _
  set c := v036057 w.A.tow058570 K (K • v.Y X ⊞₂ u.Y X)
  have w247376 : v477383.w117493 u = w225675 (u.Y X) := v477383.w865476 u X hX
  have hn1 : v477383.w117493 (v477383.w145985 1 v) = w225675 (v036057 w.A.tow058570 1 (v.Y X)) :=
    v477383.w865476 (v477383.w145985 1 v) X hX
  have hd : dist c (v036057 w.A.tow058570 K (K • v.Y X)) ≤ w225675 (u.Y X) := by
    refine (w538842 (hy.w982659 hX.1) (w284176.w982659 hX.1) K).trans (le_of_eq ?_)
    rw [dist_comm, w809199]
  have hK0 : (0 : ℝ) ≤ K := K.2
  have w941284 : w225675 (v036057 w.A.tow058570 K (K • v.Y X)) ≤ K * δ₃ := by
    rw [w847375 hX w573381 K, w889675]
    exact mul_le_mul_of_nonneg_left (hn1 ▸ h₃) hK0
  have hnc : w225675 c ≤ w225675 (u.Y X) + K * δ₃ := by
    have e : ∀ x : w.A.M.F, w225675 x = dist 0 x := fun x => by
      rw [← w809199 (0 : w.A.M.F) x, w305512]
    rw [e, e] at *
    have := dist_triangle (0 : w.A.M.F) (v036057 w.A.tow058570 K (K • v.Y X)) c
    rw [dist_comm (v036057 w.A.tow058570 K (K • v.Y X)) c] at this
    linarith
  have hip : w225675 (u.Y X) ^ 2 - K * w009972 ≤ w530770 c (u.Y X) := by
    have h1 := (w304560 (w140289 (X := w.A.M.F) X).1 (w140289 X).2
      (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.v480196 w.A.tow058570)).2.2.1 _ hu
    have hce : c = w831599 X (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.v480196 w.A.tow058570) := w705388 hB hy K
    rw [hce]
    refine le_trans ?_ h1
    rw [w044525]
    have h2 := w828581 (u.Y X) (K • v.Y X ⊞₂ u.Y X) (K • B.v480196 w.A.tow058570)
    have h3 := w828581 (u.Y X) (K • v.Y X) (u.Y X)
    rw [w659468] at h2 h3
    rw [w206583] at h3
    rw [w061283 hB hu] at h2
    have h5 := h₄ X hX
    nlinarith [mul_le_mul_of_nonneg_left h5 hK0]
  have w947800 : 0 ≤ w225675 c := w603083 c
  have hsq : w225675 c ^ 2 ≤ (w225675 (u.Y X) + K * δ₃) ^ 2 := pow_le_pow_left₀ w947800 hnc 2
  have hds := v758105 c (u.Y X)
  have w137697 : dist c (u.Y X) ^ 2 ≤
      2 * K * w009972 + 2 * K * δ₃ * v477383.w117493 u + (K : ℝ) ^ 2 * δ₃ ^ 2 := by
    rw [hds, w247376]
    nlinarith
  exact Real.le_sqrt_of_sq_le w137697

end w920300.Filter.w241133
