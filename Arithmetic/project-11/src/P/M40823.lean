module

public import P.M41636
public import P.M99404
import P.M57247

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open w034888
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : v879065 A) (n : ℕ) {δ h R : ℝ}

theorem w838166 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (w643929 c n δ h).w570589 ≤ δ + h + c.w570589 := by
  have h0 := c.w806102
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (w749166 hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.w920438 p.2, w749166 hδ]

theorem w633121 (hc : ∃ ω, c.T ω ≠ 0) {u : v879065 A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (v908891 s (w643929 c n δ h) u).T ≠ 0 := w526162 n 0 0 hc hu

private theorem w625176 (hR : c.w570589 ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.w806102.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem w105441 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (w643929 c n δ h).w464261 F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((v908891 (δ + h) (v879065.v425603 A) c).w830936 F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((v879065.v425603 A).shift !₂[0, δ]).T ω ≠ 0 := w854155
  have hd : dist (!₂[0, δ + h] : v297605) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← w703572, add_sub_cancel_left, w749166 hh]
  have w616799 : v970709 (δ + h) (v879065.v425603 A) ((v879065.v425603 A).shift !₂[0, δ]) =
      (v970709 h (v879065.v425603 A) (v879065.v425603 A)).shift !₂[0, δ] := by
    refine w581839 (v970709 h (v879065.v425603 A) (v879065.v425603 A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : v297605) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, w703572, add_comm h]
    · rfl
  have h₀ := w377601 F 0 (w643929 c n δ h) (v879065.v425603 A)
  have h₁ := w736294 F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := w154181 F n (δ + h) hc hu
  have w713276 : (v970709 0 (w643929 c n δ h) (v879065.v425603 A)).T ≠ 0 := w526162 n 0 0 hc w854155
  rw [← w373459, w930260.w006697 F _ w713276, hd] at h₁
  rw [w616799, w930260.w006697 F _ (w023125 h w854155), w999278 F hh] at h₂
  rw [w377601, v879065.w464261]
  linarith

open Classical in
theorem w522004 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.w570589 ≤ R) :
    (w482381 (δ + h) (fun _ : Unit => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 A)
        (fun i : Fin (n + 1) => v879065.v361912 fun p => if p = i then v879065.v425603 A else c) fun _ _ => 1).w830936 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (v908891 δ (w643929 c n δ h) (v879065.v425603 A)).w830936 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := w352254 F n (δ + h) hc hR
  have h₂ := w736294 F n (δ + h) !₂[0, δ] hc w854155 0
  rw [dist_zero_right, w749166 hδ] at h₂
  rw [w377601, w482841]
  refine h₁.trans ?_
  linarith [w625176 c n hR]

theorem w656205 (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.w570589 ≤ R) :
    (v908891 δ (w643929 c n δ h) (c.v563462 (h / (δ + h)))).w830936 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((v908891 (δ + h) (v879065.v425603 A) c).w830936 F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((v908891 (δ + h) (v879065.v425603 A) c).w830936 F + (δ + h) * Real.log (Fintype.card A)) +
        ((v908891 (δ + h) (v879065.v425603 A) (c.v563462 0)).w830936 F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := w896495 F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (w431928 F n (δ + h) hc hR).trans (add_le_add_right (w625176 c n hR) _)
  have hB := (w154181 F n (δ + h) (u := c.v563462 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [w377601, w377601, w377601, w482841]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end w357961.v174784
