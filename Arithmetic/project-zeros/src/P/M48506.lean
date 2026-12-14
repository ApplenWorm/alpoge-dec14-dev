module

public import P.M05019
public import P.M83858
public import P.M22193
public import P.M98983
public import P.M60904
public import P.M38689
public import P.M71475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w923932

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

set_option maxHeartbeats 800000 in
theorem w993697 {Θ T G N : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 40 ≤ T) (w743664 : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * Θ ^ 2) :
    2 * (N * (1 * G + 2)) ≤ G ^ 2 ∧
      N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ G ^ 2 ∧
      20 * N * (1 * T⁻¹) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w155282 : (0 : ℝ) < Θ ^ 2 := by positivity
  have w739633 : Θ ^ 20 * Θ ^ 20 = Θ ^ 40 := by ring
  have w134156 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 3
    norm_num at this ⊢; linarith
  have h7 : Θ ^ 7 ≤ Θ ^ 20 := pow_le_pow_right₀ w650868 (by norm_num)
  have w973315 : Θ ^ 2 * Θ ^ 3 ≤ Θ ^ 7 := by
    have : Θ ^ 2 * Θ ^ 3 = Θ ^ 5 := by ring
    rw [this]; exact pow_le_pow_right₀ w650868 (by norm_num)
  have w307901 : Θ ^ 4 * Θ ^ 3 = Θ ^ 7 := by ring
  have w172000 : Θ ^ 20 ≤ Θ ^ 40 := pow_le_pow_right₀ w650868 (by norm_num)
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w736210 : 0 < G := lt_of_lt_of_le w404670 w743664
  have hsq : ∀ X : ℝ, Θ ^ 40 ≤ X → Θ ^ 20 ≤ Real.sqrt X := by
    intro X hX
    have h1 : Real.sqrt ((Θ ^ 20) ^ 2) = Θ ^ 20 := Real.sqrt_sq (by positivity)
    rw [← h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set s := Real.sqrt G with w039754
  have hss : s * s = G := Real.mul_self_sqrt w736210.le
  have hs : Θ ^ 20 ≤ s := hsq G (hT.trans w743664)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have w360284 : N ≤ Θ ^ 20 / 1000 := by nlinarith
  have h12 : 2 * (N * (1 * G + 2)) ≤ G ^ 2 := by
    have w391614 : Θ ^ 20 ≤ G := by nlinarith
    have : 4 * N ≤ G := by nlinarith
    nlinarith
  refine ⟨h12, ?_, ?_⟩
  ·
    have w966046 : 0 < 2 * (N * (1 * G + 2)) / (1 * T⁻¹) := by positivity
    have hX : 2 * (N * (1 * G + 2)) / (1 * T⁻¹) ≤ G ^ 3 := by
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      calc 2 * (N * (1 * G + 2)) * T ≤ G ^ 2 * G :=
            mul_le_mul h12 w743664 w404670.le (by positivity)
        _ = G ^ 3 := by ring
    have w931515 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have w817782 : Real.log G = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have hL : Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ 6 * s := by
      calc _ ≤ Real.log (G ^ 3) := Real.log_le_log w966046 hX
        _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
        _ ≤ 6 * s := by rw [w817782]; linarith
    have w262360 : 0 ≤ Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) := by
      apply Real.log_nonneg
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      have : (1 : ℝ) ≤ 2 * (N * (1 * G + 2)) := by nlinarith
      nlinarith
    have hN2 : N ^ 2 ≤ 9 * Θ ^ 4 := by nlinarith
    have w472762 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4
      norm_num at this ⊢; linarith
    have w376869 : Θ ^ 4 * Θ ^ 4 ≤ Θ ^ 20 := by
      rw [← pow_add]; exact pow_le_pow_right₀ w650868 (by norm_num)
    have w679712 : 432000 * N ^ 2 ≤ s := by
      have h1 : 432000 * N ^ 2 ≤ 3888000 * Θ ^ 4 := by linarith
      have h2 : 3888000 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := by
        have : (0 : ℝ) ≤ Θ ^ 4 := by positivity
        nlinarith
      linarith
    have w688451 : 1 * G + 2 ≤ 2 * G := by nlinarith
    calc N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹))
        ≤ N * G + 2000 * N * (N * (2 * G)) * (6 * s) := by
          have hB : 2000 * N * (N * (1 * G + 2)) ≤ 2000 * N * (N * (2 * G)) := by
            have h0 : 0 ≤ 2000 * N := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w688451 (by positivity)) h0
          have e1 : N * (1 * G) = N * G := by ring
          exact add_le_add (le_of_eq e1) (mul_le_mul hB hL w262360 (by positivity))
      _ = N * G + 24000 * (N ^ 2) * G * s := by ring
      _ ≤ G ^ 2 := by
          have w852216 : Θ ^ 20 ≤ G := w172000.trans (hT.trans w743664)
          have w880662 : N ≤ G / 2 := by linarith
          have w729139 : N * G ≤ G ^ 2 / 2 := by
            calc N * G ≤ (G / 2) * G := mul_le_mul_of_nonneg_right w880662 w736210.le
              _ = G ^ 2 / 2 := by ring
          have hm : 24000 * N ^ 2 * G * s ≤ G ^ 2 / 2 := by
            have w310665 : 24000 * N ^ 2 ≤ s / 2 := by linarith
            have : 24000 * N ^ 2 * s ≤ s * s / 2 := by
              calc 24000 * N ^ 2 * s ≤ (s / 2) * s := mul_le_mul_of_nonneg_right w310665 hs0.le
                _ = s * s / 2 := by ring
            calc 24000 * N ^ 2 * G * s = (24000 * N ^ 2 * s) * G := by ring
              _ ≤ (s * s / 2) * G := mul_le_mul_of_nonneg_right this w736210.le
              _ = G ^ 2 / 2 := by rw [hss]; ring
          linarith
  ·
    have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg w404670.le, ← Real.sqrt_eq_rpow]
    set t := Real.sqrt T with w709570
    have w654578 : t * t = T := Real.mul_self_sqrt w404670.le
    have ht : Θ ^ 20 ≤ t := hsq T hT
    have w846707 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have w758833 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    have w629728 : 20 * N ≤ t := by linarith
    refine le_trans ?_ h1
    rw [h2]
    calc 20 * N * (1 * T⁻¹) = 20 * N / T := by ring
      _ ≤ t / T := div_le_div_of_nonneg_right w629728 w404670.le
      _ = t⁻¹ := by rw [← w654578, div_mul_eq_div_div, div_self w846707.ne', one_div]


theorem w960409 {w : w883580.w178017} {sc : w816080} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : w536022 κ m → ℕ → ℝ → ℝ≥0} (J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (a α)) {Θ : ℝ} (hΘ : 100 ≤ Θ)
    (hT : Θ ^ 40 ≤ sc.T) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (B : w131897 → w231710 (κ := κ) Q) (hB : w369767 B) :
    w.v090508 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y B) (sc.G ^ 2) (sc.G ^ 2) (w648824.v670591 sc 4) := by
  classical
  have hBc := (w834876 (E := fun α ω => B ω α)).1 hB
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w736210 : 0 < sc.G := by linarith
  have hcard : Fintype.card (w536022 κ m) = κ * (m + 1) := by simp [w536022]
  set N : ℝ := ((Fintype.card (w536022 κ m) + 1 : ℕ) : ℝ) with w902749
  have hN1 : 1 ≤ N := by rw [w902749]; exact_mod_cast Nat.le_add_left 1 _
  have hN : N ≤ 3 * Θ ^ 2 := by
    rw [w902749, hcard]; push_cast
    have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    nlinarith
  obtain ⟨h1, h2, h3⟩ := w993697 hΘ hT w743664 hN1 hN
  have hA1 : (1 : ℝ) ≤ 2 * (N * (1 * sc.G + 2)) := by nlinarith
  have w379370 : 1 ≤ 2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹) := by
    rw [one_mul (sc.T⁻¹), div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hA1 (by linarith)
  have w262360 := Real.log_nonneg w379370
  have w152520 : 0 ≤ N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)) := by positivity
  have w729139 : N * (1 * sc.G + 2) ≤ sc.G ^ 2 := by linarith
  have w097968 : N ≤ sc.G := by
    have : N * sc.G ≤ sc.G * sc.G := by nlinarith
    exact le_of_mul_le_mul_right this w736210
  have w360284 : N ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by linarith) w097968 3
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w404670]; linarith)
  have hΛ : 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹))) / 1 ^ 3 ≤ sc.ω.Λ := by
    rw [one_pow, div_one]
    calc 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
          Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)))
        ≤ 8 * sc.G ^ 2 * sc.G ^ 3 * sc.G ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left w729139 (by norm_num)) w360284 (by positivity)
            (by positivity)) h2 w152520 (by positivity)
      _ = 8 * sc.G ^ 7 := by ring
      _ ≤ sc.G ^ 13 * sc.G ^ 7 := by
          have : (8 : ℝ) ≤ sc.G ^ 13 := le_trans (by linarith) (le_self_pow₀ w417284 (by norm_num))
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = sc.G ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_left₀ w736210.le (le_div_self w736210.le sc.w126749 he1) 20
      _ ≤ sc.ω.Λ := sc.w659948
  have hx := w920300.w164049.w467657 (fun α => (J α).Y fun o => B o α) (fun _ => (1 : ℝ≥0)) 1 le_rfl
    (fun _ => le_rfl) sc.ω w417284 (inv_pos.2 w404670)
    (by rw [NNReal.coe_one, one_mul]; exact inv_le_one_of_one_le₀ (by linarith))
    (fun α => (J α).mean _ (hBc.1 α))
    (fun α => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (hBc.1 α)
      exact ⟨y, hy, hd.trans (sc.w174030.trans_eq (one_div _))⟩)
    (by simp only [NNReal.coe_one]; exact hΛ)
  simp only [NNReal.coe_one] at hx
  have hpi : (w889322.v361912 fun α => (J α).tow223076.tow889322).Y B =
      w381257 Finset.univ fun α => (1 : ℝ≥0) • (J α).Y fun o => B o α := by
    simp only [one_smul]; rfl
  rw [hpi]
  obtain ⟨y, hy, hd⟩ := hx
  exact ⟨y, hy.mono h1 h2, hd.trans h3⟩

theorem w959166 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : w816080, w579524 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], w518834 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : w536022 κ m, w.w514595 sc (Q' α.2) (w437361 g i₀ kl w202795 α),
    ∀ B : w131897 → w231710 (κ := κ) Q', w369767 B →
      (∃ R w488775 e : ℝ, w.v090508 ((w453656 (κ := κ) ϖ R' K).Y B) R w488775 e ∧ R ≤ sc.G ^ 64 ∧ w488775 ≤ sc.G ^ 64 ∧ e ≤ w648824.v670591 sc 4) ∧
      (∃ R w488775 e : ℝ, w.v090508 ((w889322.v361912 fun α => (J' α).tow223076.tow889322).Y B) R w488775 e ∧ R ≤ sc.G ^ 2 ∧ w488775 ≤ sc.G ^ 2 ∧ e ≤ w648824.v670591 sc 4) ∧
      w225675 ((w453656 (κ := κ) ϖ R' K).Y B) ≤ Θ ^ C ∧ w225675 ((w889322.v361912 fun α => (J' α).tow223076.tow889322).Y B) ≤ Θ ^ C := by
  obtain ⟨w040329, hcx⟩ := w841240.w831927
  refine ⟨6, w040329 + 42, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS R' hR1 w043364 sc' w745764 hω hT hG hn Q' _ hQ w119461 K J' B hB
  have w282965 := hE.w350050
  have hΘ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w394628 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.w340158).trans hS.r_le
  have w731313 : ∀ k, k ≤ w040329 + 42 → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ w650868 hk).trans hS.w241964
  obtain ⟨⟨⟨-, -⟩, hK, w491383, w874779, -⟩, -, -, -⟩ := hE
  have w857782 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w236722 : sc.T ^ 2 ≤ sc.T ^ (w040329 + 42) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := w236722.trans w874779
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138.le; positivity)
  have w185869 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) w491383
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ w202795).trans hS.w242219
    exact mul_le_mul_of_nonneg_right this g.w890138.le
  have w070453 : sc'.T ≤ ϖ := by
    rw [hT, hS.w631386]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have w263270 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.w631386]
    have w814361 : 0 ≤ g.β := g.w751549.le
    nlinarith
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hx := hcx w sc' g (w745764.mono (by omega)) Θ hΘ (by rw [hT]; exact w731313 w040329 (by omega)) κ m hS.w562341 w394628
    hS.w823281 ϖ R' w070453 w263270 (by rw [hG]; exact hR1) (by rw [hG]; exact w043364) Q'
    (by rw [hT]; exact hQ.mono (pow_le_pow_right₀ w320978 (by omega))) (by rw [hT]; exact w119461) _ K B hB
  have w032394 : w648824.v670591 sc' 4 = w648824.v670591 sc 4 := by unfold w648824.v670591; rw [hT]
  rw [hG, w032394] at hx
  have hp := w960409 J' hΘ (w731313 40 (by omega)) hS.w823281 w394628 B hB
  have hxn := w627745.w378455 hS w745764.w350050 hn (by rw [hT] at w070453; linarith) R' K B hB
  have hpn := w482768.w062719 w282965 hS J' B hB
  exact ⟨⟨_, _, _, hx, le_rfl, le_rfl, le_rfl⟩, ⟨_, _, _, hp, le_rfl, le_rfl, le_rfl⟩, hxn,
    hpn.trans (pow_le_pow_right₀ w650868 (by norm_num))⟩

end w920300.Filter.w923932
