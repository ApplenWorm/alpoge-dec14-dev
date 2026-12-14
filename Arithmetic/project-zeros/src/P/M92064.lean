module
public import P.M81327
import P.M64312
import P.M34049
import P.M46911
import P.M30227
import P.M94734
import P.M26407
import P.M68071
import P.M70893
import P.M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w182047

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w001088 {S S₁ δ : ℝ} (hr : w111917 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.v090508 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {v s : w.A.M.F} {σ : ℝ}
    (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁) (hs : IsRat w.d s (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)))
    (w361782 : dist s v ≤ δ) {η : ℝ} (hη : 1 / S ≤ η) (w387727 : η ≤ 1) :
    w.v090508 (x ⊞₂ ρ • v) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.w644784
  obtain ⟨h1, w316344, hS, w522544, hinv, w239942, w749463⟩ := hr.v487102
  have hS₁ := hr.w890057
  have h5 := hr.w758356
  have hδ1 := hr.w922889
  have w401770 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have w713722 : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ w522544]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) w522544)).trans (by linarith)
  have w178860 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  set w452652 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have w406622 : 0 ≤ w452652 := by positivity
  have w984859 : w452652 ≤ 100 * S₁ ^ 3 := by
    have : w452652 ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have w889510 : ρ * w452652 ≤ 100 * S₁ ^ 4 := by
    calc ρ * w452652 ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ w984859 w406622 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have w759598 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have w224482 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have w827815 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := w429240 w.w727006 ω hS hη w387727 (by linarith) (by linarith) (by linarith)
    (by linarith) w827815 hr' (IsRat.smul w.w727006 hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * w452652 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have w262360 : 0 ≤ Real.log S := by linarith
    have w428469 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have w777271 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * w452652 + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul w777271 w239942 (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * w452652 + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) w262360
    nlinarith
  · show dist u (x ⊞₂ ρ • v) ≤ o + ρ * δ + η
    have e1 := w903466.w933315 r (ρ • s) x (ρ • v)
    rw [w903466.v039638] at e1
    have e2 := mul_le_mul_of_nonneg_left w361782 w401770
    have w694113 := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • v)
    nlinarith


theorem w081097 {S S₁ δ : ℝ} (hr : w111917 S S₁ δ) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η) (w387727 : η ≤ 1)
    {Γ : Type} [Fintype Γ] {X : w131897 → Γ} (hX : w369767 X) {x : w.A.M.F} (hx : v050344 X x) (θ : ℝ≥0)
    (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2)
    {R D o : ℝ} (h : w.v090508 x R D o) (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η ≤ S₁)
    (hD : D ≤ S / 4) :
    w.v090508 (v036057 w.A.tow058570 θ x) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η)
      (D + S₁ ^ 6 * Real.log S) (o + θ * δ + 3 * η) := by
  obtain ⟨h1, w316344, hS, w522544, hinv, w239942, w749463⟩ := hr.v487102
  have hS₁ := hr.w890057
  have h5 := hr.w758356
  have hδ1 := hr.w922889
  have w702144 := hr.w115411
  have hind : w080701.Indep X (fun _ : w131897 => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [w063112.w147101 (A := fun ω => (fun _ : w131897 => ()) ω = z) (fun _ => Subsingleton.elim _ _), mul_one]
    exact w063112.w262259 (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨B, hB, -⟩ := w369767.w503276 hX hind
  have w469651 : v036057 w.A.tow058570 θ x = w831599 X (x ⊞₂ θ • B.v480196 w.A.tow058570) := w705388 hB hx θ
  have w484146 : w225675 (w851296 w.A.tow058570 X) ≤ σ := by
    have h2 : w225675 (w851296 w.A.tow058570 X) ^ 2 ≤ σ ^ 2 := by rw [w761826 hX.1, w369767.H hX]; exact hH
    nlinarith [w603083 (w851296 w.A.tow058570 X)]
  have hnN : w225675 (B.v480196 w.A.tow058570) = w225675 (w851296 w.A.tow058570 X) := by
    have ho : B.top w.A.tow058570 ⊞₂ B.v480196 w.A.tow058570 = 0 := w036615.w224517 (W := w.A.tow058570) B
    have e := w809199 (B.top w.A.tow058570) (B.v480196 w.A.tow058570)
    rw [ho] at e
    have e2 := w809199 (0 : w.A.M.F) (B.top w.A.tow058570)
    rw [w305512] at e2
    rw [← e, dist_comm, e2, w036615.Is.top hB]
  have w243587 : ((w142571.w747705 ⊤ B.I).move B.g.1).v818032 := (w497121 B.I).move B.g.2
  have hneg : B.v480196 w.A.tow058570 = w.A.tow058570.F ((w142571.w747705 ⊤ B.I).move B.g.1) := by
    rw [w036615.v480196, w457746]
    exact w515599 B.g (w497121 B.I)
  obtain ⟨s, hs, w361782, -⟩ := w525120 w.w727006 w243587 hσ w522544 hδ1 (by
    show w225675 (w.A.tow058570.F _) ≤ σ
    rw [← hneg, hnN]; exact w484146)
  rw [← hneg] at w361782
  have w458178 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have w982261 : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) w316344) hη
  have w178860 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  have w406622 : 0 ≤ 20 * (θ : ℝ) * σ * (1 + Real.log (σ / δ)) := by positivity
  have hA1 := w001088 hr h (by linarith) hD θ hθ hσ w249129 hs w361782 w982261 w387727
  have w262360 : 0 ≤ Real.log S := by linarith
  have w194148 : 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
    have : 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have hsq : (2 * 10 ^ 6 : ℝ) ≤ S₁ ^ 2 := by nlinarith
      have w560937 : 0 ≤ S₁ ^ 4 := by positivity
      calc 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := mul_le_mul_of_nonneg_right hsq w560937
        _ = S₁ ^ 6 := by ring
    exact mul_le_mul_of_nonneg_right this w262360
  have hA2 := w981866 hr hA1 (by linarith) (by nlinarith) hX.1 hη w387727
  rw [w469651]
  obtain ⟨u, hu, hud⟩ := hA2
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · linarith
  · have : 2 * 10 ^ 6 * S₁ ^ 4 + 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
      have w095809 : 2 * 10 ^ 8 * S₁ ^ 5 + 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ * S₁ ^ 5 := by
        have w238474 : S₁ ^ 4 ≤ S₁ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
        have w502008 : 0 ≤ S₁ ^ 5 := by positivity
        nlinarith
      calc _ ≤ S₁ * S₁ ^ 5 := by linarith
        _ = S₁ ^ 6 := by ring
    nlinarith
  · linarith

end w920300.v477383.w182047
