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

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : v879065 A) (n : ℕ)
  {δ h R : ℝ}

theorem w838166 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (w643929 c n δ h).w570589 ≤ δ + h + c.w570589 := by
  have : 0 ≤ c.w570589 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun v => ?_) (by linarith)
  rcases v with (_ | _) | ⟨p, v⟩
  iterate 2 (simp [w643929, w749166 hh]; linarith)
  · have : ‖c.d v‖ ≤ c.w570589 := le_ciSup (f := fun v => ‖c.d v‖) (Finite.bddAbove_range _) v
    have := norm_sub_le (c.d v) !₂[0, δ]
    simp [w643929, w749166 hδ] at *; linarith

theorem w633121 (hc : ∃ ω, c.T ω ≠ 0) {u : v879065 A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (v908891 s (w643929 c n δ h) u).T ≠ 0 :=
  w526162 n 0 0 hc hu

private theorem w625176 (hR : c.w570589 ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := (Real.iSup_nonneg fun _ => norm_nonneg _).trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

theorem w105441 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (w643929 c n δ h).w464261 F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((v908891 (δ + h) (v879065.v425603 A) c).w830936 F + (δ + h) * Real.log (Fintype.card A)) := by
  have hu : ∃ ω, ((v879065.v425603 A).shift !₂[0, δ]).T ω ≠ 0 := w854155
  have h1 := w930260.w006697 F (v970709 0 (w643929 c n δ h) _) (w526162 n 0 0 hc w854155) !₂[0, δ]
  have h2 := w736294 F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := w154181 F n (δ + h) hc hu
  rw [w373459] at h1
  rw [dist_eq_norm, show (!₂[0, δ + h] : v297605) - !₂[0, δ] = !₂[0, h] by
    ext i; fin_cases i <;> simp, w749166 hh] at h2
  rw [show v970709 (δ + h) (v879065.v425603 A) ((v879065.v425603 A).shift !₂[0, δ]) =
      (v970709 h (v879065.v425603 A) (v879065.v425603 A)).shift !₂[0, δ] from w581839 (v970709 h _ _) (by
        funext v; rcases v with v | v <;> ext i <;> fin_cases i <;>
          simp [v970709, v796793, v879065.v425603, v879065.shift, Sum.elim, add_comm]) rfl rfl,
    w930260.w006697 F _ (w023125 h w854155), w999278 F hh, ← w377601] at h3
  unfold v879065.w464261
  linarith [w377601 F 0 (w643929 c n δ h) (v879065.v425603 A)]

open Classical in
theorem w522004 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.w570589 ≤ R) :
    (w482381 (δ + h) (fun _ : Unit => v879065.v361912 fun _ : Fin (n + 1) => v879065.v425603 A)
        (fun i : Fin (n + 1) => v879065.v361912 fun p => if p = i then v879065.v425603 A else c)
        fun _ _ => 1).w830936 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (v908891 δ (w643929 c n δ h) (v879065.v425603 A)).w830936 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have h2 := w736294 F n (δ + h) !₂[0, δ] hc w854155 0
  rw [dist_zero_right, w749166 hδ] at h2
  rw [w377601, w482841]
  linarith [w352254 F n (δ + h) hc hR, w625176 c n hR]

theorem w656205 (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.w570589 ≤ R) :
    (v908891 δ (w643929 c n δ h) (c.v563462 (h / (δ + h)))).w830936 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) *
          ((n + 1) * ((v908891 (δ + h) (v879065.v425603 A) c).w830936 F + (δ + h) * Real.log (Fintype.card A)) +
            7 * R * Real.log (n + 1)) +
      δ / (δ + h) *
          (n * ((v908891 (δ + h) (v879065.v425603 A) c).w830936 F + (δ + h) * Real.log (Fintype.card A)) +
            ((v908891 (δ + h) (v879065.v425603 A) (c.v563462 0)).w830936 F +
              (δ + h) * Real.log (Fintype.card A))) := by
  have hl : δ + h ≠ 0 := by linarith
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := w896495 F n (δ + h) hc hs ht (by field_simp <;> ring)
  rw [show δ / (δ + h) * (δ + h) = δ by field_simp] at h2
  simp only [w377601, w482841]
  linarith [mul_le_mul_of_nonneg_left (w625176 c n hR) hs,
    mul_le_mul_of_nonneg_left (w431928 F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (w154181 F n (δ + h) hc (u := c.v563462 0) hc) ht]

end w357961.v174784
