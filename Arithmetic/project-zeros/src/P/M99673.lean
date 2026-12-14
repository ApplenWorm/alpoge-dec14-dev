module
public import P.M75473
public import P.M97304
public import P.M73955
public import P.M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w037306

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

theorem w428931 {S S₁ : ℝ} (hS₁ : 10 ^ 40 ≤ S₁) (hS : S₁ ^ 8 ≤ S) :
    S₁ ^ 7 * Real.log S ≤ S / 10 ^ 12 := by
  have w807230 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hP0 : 0 < S₁ ^ 7 := pow_pos w807230 7
  have hS0 : 0 < S := lt_of_lt_of_le (pow_pos w807230 8) hS
  have hu1 : 1 ≤ S / S₁ ^ 8 := by rw [le_div_iff₀ (pow_pos w807230 8)]; linarith
  have w240064 : S = S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by field_simp <;> ring
  have w702144 : Real.log S = Real.log (S / S₁ ^ 8) + 8 * Real.log S₁ := by
    rw [Real.log_div hS0.ne' (pow_pos w807230 8).ne', Real.log_pow]; push_cast; ring
  have hlu : Real.log (S / S₁ ^ 8) ≤ S / S₁ ^ 8 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < S / S₁ ^ 8)]
  have hsq := Real.sq_sqrt w807230.le
  have w494859 := Real.sqrt_pos.2 w807230
  have w239942 : Real.log S₁ ≤ 2 * Real.sqrt S₁ := by
    have := Real.log_le_sub_one_of_pos w494859
    rw [Real.log_sqrt w807230.le] at this
    linarith
  have w465210 : 10 ^ 20 ≤ Real.sqrt S₁ := by
    have := Real.sqrt_le_sqrt (show ((10 : ℝ) ^ 20) ^ 2 ≤ S₁ by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hC : 32 * 10 ^ 12 * Real.sqrt S₁ ≤ S₁ := by
    have := mul_le_mul_of_nonneg_left w465210 (Real.sqrt_nonneg S₁)
    have h2 : Real.sqrt S₁ * Real.sqrt S₁ = S₁ := Real.mul_self_sqrt w807230.le
    nlinarith
  have f1 : S₁ ^ 7 * Real.log (S / S₁ ^ 8) ≤ S₁ ^ 7 * (S / S₁ ^ 8) := mul_le_mul_of_nonneg_left hlu hP0.le
  have f2 : S₁ ^ 7 * Real.log S₁ ≤ S₁ ^ 7 * (2 * Real.sqrt S₁) := mul_le_mul_of_nonneg_left w239942 hP0.le
  have w207706 : S₁ ^ 7 * (32 * 10 ^ 12 * Real.sqrt S₁) ≤ S₁ ^ 7 * S₁ := mul_le_mul_of_nonneg_left hC hP0.le
  have w816711 : S₁ ^ 7 * S₁ ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_pos hP0 w807230).le
    linarith
  have w337210 : S₁ ^ 7 * (S / S₁ ^ 8) * (2 * 10 ^ 12) ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP0.le (by linarith))
  rw [w702144]
  nth_rewrite 2 [w240064]
  linarith

theorem w862392 (β : ℝ) (r : ℕ) (l : Fin (w021946 β r + 1)) : (w398373 β r l : ℝ) ≤ 1 := by
  have h : ((w021946 β r - l + r : ℕ) : ℝ≥0) ≤ (w288658 β r : ℝ≥0) := by
    exact_mod_cast (show w021946 β r - (l : ℕ) + r ≤ w288658 β r by unfold w288658; omega)
  have := div_le_one_of_le₀ h (by positivity)
  unfold w398373
  exact_mod_cast this

theorem w809944 (β : ℝ) (r : ℕ) : ∑ l, (w398373 β r l : ℝ) ≤ (w021946 β r : ℝ) + 1 := by
  refine (Finset.sum_le_sum fun l _ => w862392 β r l).trans ?_
  simp

theorem w217837 {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {q : ℕ} [NeZero q] (v : v617641) (q' : ℕ) [NeZero q'] (Y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q)) :
    w117493 (w803705 (β := β) v q' Y) ≤ w117493 Y := by
  have h1 := w920300.v173046.w251047 (w := w) (q := fun _ : w386538 Φ β r => q) (q' := fun _ : w386538 Φ β r => q')
    v (2 * r : ℝ≥0) (w889322.smul (w288658 β r : ℝ≥0) Y)
  rw [w920300.v599355.w770330.w278043] at h1
  unfold w803705
  rw [w920300.v599355.w770330.w278043]
  have hρ : (0 : ℝ) < (w288658 β r : ℝ) := by
    have : 0 < w288658 β r := by unfold w288658; omega
    exact_mod_cast this
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h2

theorem w784073 {ρ r' N z R D δ S S₁ W K : ℝ} (hK : 10 ^ 40 ≤ K) (hρ : 2 ≤ ρ) (hr' : 0 ≤ r') (hN : 0 ≤ N)
    (hz : 1 ≤ z) (hR : 0 ≤ R) (w547309 : 0 ≤ W) (w537358 : W ≤ r' + 1) (hr : w142918 S S₁ δ)
    (hS₁ : K * ρ * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁) * (r' + 1) ≤ S₁)
    (hD : ρ * (r' + 1) ^ 2 * D ≤ S / 10 ^ 10) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * D + (r' + 1) * S₁ ^ 6 * Real.log S ≤ S ∧
    1 ≤ Real.sqrt ((r' + 1) * (N * z + 1)) ∧ Real.sqrt ((r' + 1) * (N * z + 1)) ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧
    ρ * ((r' + 1) * (R + δ)) + 20 * (ρ + 1) * Real.sqrt ((r' + 1) * (N * z + 1)) *
      (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) + ρ + 3 ≤ S₁ ∧
    ρ * (W * D + (r' + 1) * S₁ ^ 6 * Real.log S) + (ρ + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 ∧
    Real.sqrt ((r' + 1) * (N * z + 1)) * (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) ≤
      3 * ((r' + 1) * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁)) := by
  have w264695 := hr.w890057
  have w578125 := hr.w458423
  have hδ1 := hr.w922889
  have w496678 := hr.w252365
  have w088852 := hr.w414919
  have w807230 : 0 < S₁ := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr w807230) w578125
  have w502370 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le w807230]; linarith [Real.exp_one_lt_d9]
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w990699 : 0 ≤ N * z := mul_nonneg hN (by linarith)
  set A := Real.sqrt (N * z + 1) with w948971
  have hA1 : 1 ≤ A := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have w671926 : 0 ≤ A := by linarith
  set X := R + 1 + A * Real.log S₁ with w836095
  have w611673 : A ≤ A * Real.log S₁ := le_mul_of_one_le_right w671926 w502370
  have hX1 : 1 ≤ X := by linarith
  set B := Real.sqrt (r' + 1) with w332491
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r' + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have w404045 : B ^ 2 = r' + 1 := Real.sq_sqrt (by linarith)
  have w896707 : B ≤ r' + 1 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  set σ := Real.sqrt ((r' + 1) * (N * z + 1)) with w978826
  have w182812 : σ = B * A := Real.sqrt_mul (by linarith) _
  have hσ1 : 1 ≤ σ := by rw [w182812]; exact one_le_mul_of_one_le_of_one_le hB1 hA1
  have w901466 : σ ≤ (r' + 1) * A := by rw [w182812]; exact mul_le_mul_of_nonneg_right w896707 w671926
  have w146387 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have hQP : (r' + 1) * X * 1 ≤ (r' + 1) * X * ρ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w026508 : ρ * 1 ≤ ρ * (X * (r' + 1)) :=
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hX1 (by linarith)) (by linarith)
  have hP0 : 0 ≤ ρ * X * (r' + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have w655215 : (r' + 1) * 1 ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
  have hKP : 10 ^ 40 * (ρ * X * (r' + 1)) ≤ S₁ :=
    le_trans (mul_le_mul_of_nonneg_right hK hP0) (by linarith)
  have w135716 : 10 ^ 40 ≤ S₁ := by linarith
  have hPL := w428931 w135716 w496678
  have w007632 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) w702144
  have hL : S₁ * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 12 := by
    have : S₁ * (S₁ ^ 6 * Real.log S) = S₁ ^ 7 * Real.log S := by ring
    linarith
  have hρr : ρ * (r' + 1) * 1 ≤ ρ * (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (mul_nonneg (by linarith) (by linarith))
  have g1 : (ρ * (r' + 1)) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) w007632
  have g2 : (ρ + 3) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) w007632
  have w731638 : (r' + 1) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) w007632
  have w058356 : (r' + 1) * D ≤ S / 10 ^ 10 ∧ ρ * (W * D) ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · have e1 : W * D ≤ (r' + 1) * D := mul_le_mul_of_nonneg_right w537358 hD0
      have e2 : (r' + 1) * D ≤ (ρ * (r' + 1)) * ((r' + 1) * D) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) hD0)
          (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      have w694113 : ρ * (W * D) ≤ ρ * ((r' + 1) * D) := mul_le_mul_of_nonneg_left e1 (by linarith)
      have w033666 : ρ * ((r' + 1) * D) ≤ ρ * ((r' + 1) * ((r' + 1) * D)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (by linarith) hD0) (by linarith))
          (by linarith)
      constructor <;> linarith
    · have e1 : 0 ≤ W * (-D) := mul_nonneg w547309 (by linarith)
      have e2 : 0 ≤ ρ * (W * (-D)) := mul_nonneg (by linarith) e1
      have w694113 : 0 ≤ (r' + 1) * (-D) := mul_nonneg (by linarith) (by linarith)
      constructor <;> linarith
  have w615384 : 1 / δ ≤ S₁ := by
    rw [div_le_iff₀ w522544]; rw [div_le_iff₀ w807230] at w578125; linarith
  have w556976 : (r' + 1) * A ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w413779 : σ ≤ S₁ := by linarith
  have w274796 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_eq_mul_one_div, sq]; exact mul_le_mul w413779 w615384 (one_div_pos.mpr w522544).le w807230.le
  have w650891 : Real.log (σ / δ) ≤ 2 * Real.log S₁ := by
    have := Real.log_le_log (div_pos (by linarith) w522544) w274796
    rw [Real.log_pow] at this; push_cast at this; linarith
  have w456038 : σ * (1 + Real.log (σ / δ)) ≤ σ * (3 * Real.log S₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w475049 : σ * Real.log S₁ ≤ (r' + 1) * A * Real.log S₁ := mul_le_mul_of_nonneg_right w901466 (by linarith)
  have w303567 : (r' + 1) * (A * Real.log S₁) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w644470 : σ * (1 + Real.log (σ / δ)) ≤ 3 * ((r' + 1) * X) := by linarith
  have w824431 : (ρ + 1) * (σ * (1 + Real.log (σ / δ))) ≤ (ρ + 1) * (3 * ((r' + 1) * X)) :=
    mul_le_mul_of_nonneg_left w644470 (by linarith)
  have w353047 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
  have w629055 : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w839076 : (r' + 1) * (R + 1) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, hσ1, w413779, by linarith, by linarith, by linarith, by linarith, w644470⟩

theorem w151375 {t K r' X B R δ o R₀ w492604 : ℝ} (ht : 1 ≤ t) (hK : 10 ^ 40 ≤ K) (hr' : 0 ≤ r') (hX1 : 1 ≤ X)
    (hB : 1 ≤ B) (ho : 0 ≤ o) (hδ : δ ≤ 1) (w365658 : R + δ ≤ X) (w644470 : w492604 ≤ 3 * ((r' + 1) * X))
    (hR₀ : t * (K * X * (r' + 1) + K * B * (o + 1)) + 2 ≤ R₀) :
    t * ((r' + 1) * (R + δ) + 40 * w492604 + 4 + (B * o + δ + 6 * δ)) + 4 ≤ R₀ := by
  have f1 : (r' + 1) * (R + δ) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left w365658 (by linarith)
  have f2 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have w207706 : 127 * ((r' + 1) * X) ≤ K * ((r' + 1) * X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w816711 : 7 * (B * (o + 1)) ≤ K * (B * (o + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have w337210 : 0 ≤ B * o := mul_nonneg (by linarith) ho
  have hI : (r' + 1) * (R + δ) + 40 * w492604 + 4 + (B * o + δ + 6 * δ) + 2 ≤ K * X * (r' + 1) + K * B * (o + 1) := by
    linarith
  have w182488 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ t)
  linarith

theorem w549678 {t K w201609 B r' ν o δ R₀ w260169 w435135 w112691 w696289 w100351 M w129794 w939296 w303567 : ℝ} (w809222 : w303567 = 3)
    (ht : 1 ≤ t) (hK : 10 ^ 40 * (|w201609| + 1) ≤ K) (hB : 1 ≤ B) (w347809 : B ^ 2 = r' + 1) (hν : 0 ≤ ν)
    (ho : 0 ≤ o) (hδ : δ ≤ 1) (hR₀ : 2 ≤ R₀) (w859586 : 0 ≤ w435135) (w471743 : 0 ≤ w129794) (w229907 : w129794 ≤ 7 / 5)
    (w606556 : 0 ≤ w939296) (w362824 : w939296 ≤ 2 * Real.log (2 * R₀)) (w401236 : 0 ≤ w100351) (w646646 : 0 ≤ M)
    (hM : M ≤ t * (B * ν + (B * o + δ + 6 * δ)) + 4) (w619914 : w100351 ≤ 3 * M ^ 2)
    (w886503 : w696289 ≤ 3 * (t * (w260169 + (r' + 1) * w435135 + 3 * w435135)))
    (hF : w112691 ≤ w696289 + w201609 * w303567 ^ 2 * w129794 * w100351 + w201609 * w303567 * R₀ * w939296) :
    w112691 / (w303567 * t) ≤ w260169 + K * t * (r' + 1) * (ν + o + 1) ^ 2 + K * R₀ * Real.log (2 * R₀) / t +
      K * (r' + 1) ^ 2 * w435135 := by
  subst w809222
  have w846707 : 0 < t := by linarith
  have hK1 : 10 ^ 40 ≤ K := by linarith [abs_nonneg w201609]
  have w440341 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r' + 1 := by nlinarith
  have w597482 : 0 ≤ (r' + 1) * (ν + o + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a1 : t * δ ≤ t := mul_le_of_le_one_right (by linarith) hδ
  have a2 : t ≤ t * B := le_mul_of_one_le_right (by linarith) hB
  have a3 : 0 ≤ t * B * (ν + o) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have w957858 : M ≤ 11 * (t * B * (ν + o + 1)) := by linarith
  have hM2 : M ^ 2 ≤ 121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by
    have h1 := mul_self_le_mul_self w646646 w957858
    have h2 : (11 * (t * B * (ν + o + 1))) * (11 * (t * B * (ν + o + 1))) =
        121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by rw [← w347809]; ring
    have h3 : M ^ 2 = M * M := sq M
    linarith
  have w404670 : 0 ≤ t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2) := mul_nonneg (sq_nonneg _) w597482
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * t)]
  have e1 : K * R₀ * Real.log (2 * R₀) / t * (3 * t) = 3 * (K * R₀ * Real.log (2 * R₀)) := by
    field_simp <;> ring
  have hsq : r' + 1 ≤ (r' + 1) ^ 2 := by nlinarith
  have w156710 : 4 * (r' + 1) ^ 2 ≤ K * (r' + 1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have f1 : t * w435135 * ((r' + 1) + 3) ≤ t * w435135 * (K * (r' + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) w859586)
  have f2 : w201609 * (9 * w129794 * w100351) ≤ |w201609| * (9 * w129794 * w100351) :=
    mul_le_mul_of_nonneg_right (le_abs_self w201609) (mul_nonneg (mul_nonneg (by norm_num) w471743) w401236)
  have w207706 : w129794 * w100351 ≤ 7 / 5 * w100351 := mul_le_mul_of_nonneg_right w229907 w401236
  have w816711 : |w201609| * (9 * w129794 * w100351) ≤ |w201609| * (4574 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have w337210 : 4574 * |w201609| * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) ≤
      3 * K * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg w201609]) w404670
  have w182488 : w201609 * (3 * R₀ * w939296) ≤ |w201609| * (3 * R₀ * w939296) :=
    mul_le_mul_of_nonneg_right (le_abs_self w201609) (mul_nonneg (by linarith) w606556)
  have w544219 : |w201609| * (3 * R₀ * w939296) ≤ |w201609| * (3 * R₀ * (2 * Real.log (2 * R₀))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w362824 (by linarith)) (abs_nonneg _)
  have w075745 : 6 * |w201609| * (R₀ * Real.log (2 * R₀)) ≤ 3 * K * (R₀ * Real.log (2 * R₀)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg w201609]) (mul_nonneg (by linarith) w440341)
  linarith

end w920300.v468098.w037306

