module
public import P.M67883
public import P.M83041

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w057328.w677458
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w711699 {d T β Y τ q : ℝ} {n c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hd : d ≤ T) (w579870 : 0 ≤ d)
    (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hY : 1 ≤ Y ^ n) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ q) (hτ : β⁻¹ ≤ τ) :
    10 * d * Y ^ n ≤ τ * q := by
  have hB1 : 1 ≤ β * T := by nlinarith
  have w354342 : 2 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul hc (show 2 ≤ n + 1 by omega)
    omega
  have w462571 : (β * T) ^ 2 ≤ (β * T) ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 w354342
  have h1 : 10 * d ≤ T * T := by nlinarith
  have h2 : T * T * β ≤ (β * T) ^ 2 := by
    have : β ≤ β * β := by nlinarith
    have w414016 : 0 ≤ T * T := by positivity
    nlinarith
  have w754179 : 10 * d * β ≤ (β * T) ^ (c * (n + 1)) := by nlinarith
  have w814361 : 0 < β := by linarith
  have w597482 : 0 ≤ Y ^ n := by linarith
  have w190203 : 0 ≤ q := le_trans (mul_nonneg w597482 (pow_nonneg (by linarith) _)) hq
  calc 10 * d * Y ^ n = β⁻¹ * (Y ^ n * (10 * d * β)) := by field_simp
    _ ≤ β⁻¹ * (Y ^ n * (β * T) ^ (c * (n + 1))) := by gcongr
    _ ≤ β⁻¹ * q := by gcongr
    _ ≤ τ * q := by gcongr

theorem w903960 {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (w032021 : 1 ≤ Γ)
    (w994558 : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have w080301 : 0 < Γ ^ j := pow_pos (by linarith) _
  have w462811 : Γ ^ j ≤ B ^ (8 * n + 4) := by
    calc Γ ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ (by linarith) w994558 _
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have w391614 : Γ ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc Γ ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ (by linarith) w994558 _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have w400209 : B ^ (30 * cH) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have w238992 : B ^ (4 * n + 12) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have w076856 : 0 ≤ B ^ (30 * cH + 12 * n + 16) := pow_nonneg hB0 _
  have w303042 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (c * (n + 1)) := by
    have h1 : B ^ (30 * cH + 12 * n + 16 + 1) ≤ B ^ (c * (n + 1)) := by
      apply pow_le_pow_right₀ hB1
      have : 12 * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
      have : c * (n + 1) = c * n + c := by ring
      omega
    have h2 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (30 * cH + 12 * n + 16 + 1) := by
      rw [pow_succ B (30 * cH + 12 * n + 16), mul_comm (B ^ (30 * cH + 12 * n + 16)) B]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) w076856
    exact h2.trans h1
  have w597482 : 0 ≤ Y ^ n := by linarith
  have w456038 : A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH) * B ^ (8 * n + 4) := by
          apply mul_le_mul hA w462811 w080301.le (mul_nonneg w597482 (pow_nonneg hB0 _))
      _ = Y ^ n * (B ^ (30 * cH) * B ^ (8 * n + 4)) := by ring
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by gcongr
  have w475049 : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc Γ ^ (n + 3) * Γ ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul w391614 w462811 w080301.le (pow_nonneg hB0 _)
      _ ≤ B ^ (30 * cH + 12 * n + 16) := w238992
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := le_mul_of_one_le_left w076856 hY
  have w303567 : 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) ≤ q := by
    calc 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) = Y ^ n * (2 * B ^ (30 * cH + 12 * n + 16)) := by ring
      _ ≤ Y ^ n * B ^ (c * (n + 1)) := by gcongr
      _ ≤ q := hq
  have key : A * Γ ^ j ≤ sd * Γ ^ j := by linarith
  exact le_of_mul_le_mul_right key w080301

theorem w097543 {d T : ℝ} {sd q : ℕ} (w579870 : 0 ≤ d) (hle : sd ≤ q) (hq : d * Real.log q ≤ T) (hT : 1 ≤ T) :
    d * Real.log sd ≤ T ^ 30 := by
  have w967419 : T ≤ T ^ 30 := le_self_pow₀ hT (by norm_num)
  rcases Nat.eq_zero_or_pos sd with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, mul_zero]; linarith
  · have w463900 : Real.log (sd : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
    nlinarith [mul_le_mul_of_nonneg_left w463900 w579870]

theorem w975835 (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ sc₂ : w816080, w960510 w sc sc₂ g c₂ cF →
      (∀ α, 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc₂.τ * q α) ∧
      (∀ x : Ps × κ × Fin (2 * sc.n + 1),
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ w115894 (Ps := Ps) g sc.T sc.n q (Sum.inr x) ∧
        (Fintype.card w.D : ℝ) * Real.log (w115894 (Ps := Ps) g sc.T sc.n q (Sum.inr x)) ≤ sc₂.T) ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Fintype.card (w820567 κ Ps sc.n) ≤ sc.T ^ 5 ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
  refine ⟨30 * cH + 40, ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ Θ _ _ X V Ps s h w142431 sc₂ hI
  obtain ⟨⟨⟨_, _⟩, _, _, w605108, w691213, _, _, _, _⟩, _, _, w916902⟩ := h.w654594
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w605108
  have hB : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have w726002 : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra w713276
      rw [Finset.not_nonempty_iff_eq_empty] at w713276
      have h1 := sc.ω.w654244
      rw [w713276, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.w694196 P hP).1.trans (sc.w694196 P hP).2
  have hY : (100 : ℝ) ≤ sc.Y := by
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hB1 (by omega)
    linarith
  have w515559 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have w387251 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have w798550 : w.w809109 ≤ sc.T := (le_self_pow₀ (by linarith) (by norm_num)).trans w916902
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans w798550
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcf : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have w803736 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hcf]
  have hn : (sc.n : ℝ) ≤ sc.T := by
    have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    have hl : (1 : ℝ) ≤ Real.log sc.Y := by
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := sc.w746105
    nlinarith
  have hT₂ : sc₂.T = sc.T ^ 30 := hI.1.2.2.2.2
  have hτ₂ : g.β⁻¹ ≤ sc₂.τ := hI.2.2.1.2.1
  refine ⟨fun α => w711699 w879478 w195375 w958299 w579870 (by omega) sc.w098468 w515559 (h.side α) hτ₂, ?_, ?_, ?_⟩
  · rintro ⟨p, α, j⟩
    have hP2 : 2 ≤ w147085 p.1 := (p.1.1.P).2.two_le
    have w790002 : ((w147085 p.1 : ℕ) : ℝ) ≤ sc.T := h.w775467 p.1 p.2
    have hX1 : 1 < w685664 g sc.T := by
      unfold w685664
      have : g.β * sc.T ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ hB1 (by norm_num)
      linarith
    obtain ⟨w075759, w518498, -⟩ := w933451 hP2 hX1
    have w032021 : (1 : ℝ) ≤ w263051 (w147085 p.1) (w685664 g sc.T) := le_trans hX1.le w075759
    have w994558 : (w263051 (w147085 p.1) (w685664 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
      have w703352 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) w195375
      have h1 : ((w147085 p.1 : ℕ) : ℝ) * w685664 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
        unfold w685664
        exact mul_le_mul_of_nonneg_right (w790002.trans w703352) (pow_nonneg (by linarith) _)
      have h2 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
      linarith
    have hq : w115894 (Ps := Ps) g sc.T sc.n q (Sum.inr (p, α, j)) =
        w459440 (w147085 p.1) (w685664 g sc.T) sc.n (q α) (j.1 + 1) := rfl
    rw [hq]
    obtain ⟨hb1, hb2⟩ := w041712 (w147085 p.1) (w685664 g sc.T) sc.n (q α) (j.1 + 1)
    have hS : (w202426 (w147085 p.1) (w685664 g sc.T) sc.n : ℝ) =
        (w263051 (w147085 p.1) (w685664 g sc.T) : ℝ) ^ (sc.n + 3) := by
      simp [w202426]
    rw [hS] at hb2
    have hj : j.1 + 1 ≤ 2 * sc.n + 1 := j.2
    refine ⟨?_, ?_⟩
    · have w214683 : (g.β * sc₂.T) ^ cH ≤ (g.β * sc.T) ^ (30 * cH) := by
        rw [hT₂, pow_mul]
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
        have : g.β ≤ g.β ^ 30 := le_self_pow₀ w195375 (by norm_num)
        calc g.β * sc.T ^ 30 ≤ g.β ^ 30 * sc.T ^ 30 :=
              mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
          _ = (g.β * sc.T) ^ 30 := (mul_pow g.β sc.T 30).symm
      have hA : sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cH) :=
        mul_le_mul_of_nonneg_left w214683 (by linarith)
      push_cast at hb2
      exact w903960 hB w515559 w032021 w994558 hj hc hA (h.side α) hb2
    · rw [hT₂]
      have hle : w459440 (w147085 p.1) (w685664 g sc.T) sc.n (q α) (j.1 + 1) ≤ q α := by
        have hpos : 0 < w263051 (w147085 p.1) (w685664 g sc.T) := by exact_mod_cast (lt_of_lt_of_le one_pos w032021)
        have : 1 ≤ w263051 (w147085 p.1) (w685664 g sc.T) ^ (j.1 + 1) := Nat.one_le_pow _ _ hpos
        exact (Nat.le_mul_of_pos_right _ this).trans hb1
      exact w097543 w579870 hle (w142431 α) w857782
  · have w787238 : (10 : ℝ) ^ 20 ≤ sc.T := by
      have : (100 : ℝ) ^ 10 ≤ w.w809109 ^ 10 := pow_le_pow_left₀ (by norm_num) w387251 10
      norm_num at this ⊢
      linarith
    have hdr : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
      have hc0 : (0 : ℝ) ≤ w.w809109 := by linarith
      have h1 : w.w809109 = (w.w809109 ^ 10) ^ ((1 : ℝ) / 10) := by
        have := Real.pow_rpow_inv_natCast hc0 (n := 10) (by norm_num)
        rw [Nat.cast_ofNat] at this
        rw [one_div]; exact this.symm
      rw [← hcf]
      calc (Fintype.card w.D : ℝ) ≤ w.w809109 := hdc
        _ = (w.w809109 ^ 10) ^ ((1 : ℝ) / 10) := h1
        _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (pow_nonneg hc0 _) w916902 (by norm_num)
    rw [w803736, hcf]
    exact h.w291243 w787238 hdr hn
  · rw [w803736]; exact w958299

end w883580.Field.v690086.w993584.w057328.w677458
