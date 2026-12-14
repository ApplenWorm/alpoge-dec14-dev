module

public import P.M05019
public import P.M83858
public import P.M48506
public import P.M58445
public import P.M88966
public import P.M71475
public import P.M41890

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w280225

theorem w319302 {P Θ u e₁ e₂ a b S : ℝ} (hΘ : 100 ≤ Θ) (hP : 1 ≤ P) (hu0 : 0 < u)
    (w734126 : u * (P * Θ ^ 2) ≤ 1) (he₁ : 0 ≤ e₁) (w681563 : e₁ ≤ u) (he₂ : 0 ≤ e₂) (w192703 : e₂ ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ P) (hb : 0 ≤ b) (hb' : b ≤ P) (hS : 0 < S) :
    (a + b) * (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) +
      (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) ^ 2 / 2 ≤ 1 / 2 := by
  have w376869 : 8 * S * (u ^ 2 / (8 * S)) = u ^ 2 := by field_simp
  rw [w376869, Real.sqrt_sq hu0.le]
  set E := 2 * (e₁ + e₂ + 4 * u) + u with hE
  have w076856 : 0 ≤ E := by rw [hE]; linarith
  have w050486 : E ≤ 13 * u := by rw [hE]; linarith
  have w155282 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have w831134 : u * P * 10000 ≤ 1 := by
    have h1 : u * P * 10000 ≤ u * P * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left w155282 (mul_nonneg hu0.le (by linarith))
    nlinarith
  have hu : u * 10000 ≤ 1 := by nlinarith
  have h1 : (a + b) * E ≤ (2 * P) * (13 * u) :=
    mul_le_mul (by linarith) w050486 w076856 (by linarith)
  have h2 : E ^ 2 ≤ (13 * u) ^ 2 := pow_le_pow_left₀ w076856 w050486 2
  nlinarith

theorem w060139 {G u Λ B₁ B₂ : ℝ} (hG : 100 ≤ G) (hu0 : 0 < u) (hu1 : u ≤ 1) (huG : 1 ≤ u * G)
    (hΛ : G ^ 13 ≤ Λ) (hB₁ : B₁ ≤ G ^ 2) (hB₂ : B₂ ≤ G ^ 2) :
    1 / 2 + (B₁ + B₂ + 2000 * (G ^ 2 + 2 * u) * (2 * (G ^ 2 + 2 * u) / u)) /
      (u ^ 2 / (8 * (G ^ 2 + 2 * u)) * Λ) < 1 := by
  set S := G ^ 2 + 2 * u with w677583
  have w688451 : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have hS1 : G ^ 2 ≤ S := by rw [w677583]; linarith
  have w578794 : S ≤ 3 * G ^ 2 := by rw [w677583]; linarith
  have hS0 : 0 < S := by linarith
  have w736210 : 0 < G := by linarith
  have hinv : 1 / u ≤ G := by rw [div_le_iff₀ hu0]; linarith
  have hnum : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 2 * G ^ 2 + 4000 * S ^ 2 * G := by
    have e : 2000 * S * (2 * S / u) = 4000 * S ^ 2 * (1 / u) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4000 * S ^ 2)
    linarith
  have w641307 : S ^ 2 ≤ 9 * G ^ 4 := by nlinarith
  have w815542 : 2 * G ^ 2 + 4000 * S ^ 2 * G ≤ 36002 * G ^ 5 := by
    have h1 : 4000 * S ^ 2 * G ≤ 36000 * G ^ 5 := by nlinarith
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 5 := by
      have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hu2 : 1 ≤ u ^ 2 * G ^ 2 := by nlinarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < u ^ 2 / (8 * S) * Λ := by positivity
  have w394784 : (100000000 : ℝ) ≤ G ^ 4 := by nlinarith
  have w036682 : 16 * S * (36002 * G ^ 5) * G ^ 2 < Λ := by
    have h1 : 16 * S * (36002 * G ^ 5) * G ^ 2 ≤ 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 := by
      have : 0 ≤ (36002 * G ^ 5) * G ^ 2 := by positivity
      nlinarith
    have h2 : 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 = 1728096 * G ^ 9 := by ring
    have h3 : 1728096 * G ^ 9 < G ^ 4 * G ^ 9 := by
      have : 0 < G ^ 9 := by positivity
      nlinarith
    have h4 : G ^ 4 * G ^ 9 = G ^ 13 := by ring
    linarith
  have w762077 : (B₁ + B₂ + 2000 * S * (2 * S / u)) / (u ^ 2 / (8 * S) * Λ) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have hN : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 36002 * G ^ 5 := hnum.trans w815542
    have w595136 : 0 ≤ 36002 * G ^ 5 := by positivity
    have w800715 : Λ ≤ u ^ 2 * G ^ 2 * Λ := by nlinarith
    have e : 1 / 2 * (u ^ 2 / (8 * S) * Λ) = u ^ 2 * Λ / (16 * S) := by field_simp; ring
    rw [e, lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * S)]
    have h5 : 16 * S * (36002 * G ^ 5) * G ^ 2 < u ^ 2 * G ^ 2 * Λ := lt_of_lt_of_le w036682 w800715
    have w911673 : (B₁ + B₂ + 2000 * S * (2 * S / u)) * (16 * S) ≤ 36002 * G ^ 5 * (16 * S) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h7 : 36002 * G ^ 5 * (16 * S) * G ^ 2 < u ^ 2 * Λ * G ^ 2 := by linarith
    have w784110 : 0 < G ^ 2 := by positivity
    have w376869 := lt_of_mul_lt_mul_right h7 w784110.le
    linarith
  linarith

end w920300.Filter.w280225

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w462652 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : w816080, w579524 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], w518834 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : w536022 κ m, w.w514595 sc (Q' α.2) (w437361 g i₀ kl w202795 α),
    ∀ B : w131897 → w231710 (κ := κ) Q', w369767 B →
      5 * κ * (w625294 m : ℝ) * (w868153 - ε / 2) - 1 ≤
        w530770 ((w453656 (κ := κ) ϖ R' K).Y B) ((w889322.v361912 fun α => (J' α).tow223076.tow889322).Y B) := by
  obtain ⟨w757551, w032096, ha⟩ := w923932.w959166 hH
  obtain ⟨w686899, cp, hp⟩ := w923932.w876922 hH
  obtain ⟨cs, hs⟩ := w022462 (w757551 + 2) 0
  refine ⟨w757551 + w686899, w032096 + cp + cs + 416, ?_⟩
  intro w sc g hE ε Θ r κ m N w595136 ϖ i₀ kl w202795 hS R' w313588 w062886 sc' w745764 hω hT hG hn Q' w970897 w764736 w640174 K J' B hB
  have w813904 := hE.w430472
  have w741467 : w518834 ((g.β * sc.T) ^ w032096) Q' := w764736.mono (pow_le_pow_right₀ w813904 (by omega))
  have hfp : w518834 ((g.β * sc.T) ^ cp) Q' := w764736.mono (pow_le_pow_right₀ w813904 (by omega))
  obtain ⟨⟨R₁, B₁, e₁, hx, hR₁, hB₁, he₁⟩, ⟨R₂, B₂, e₂, hy, hR₂, hB₂, he₂⟩, hnx, hny⟩ :=
    ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) R' w313588 w062886 sc'
      (w745764.mono (by omega)) hω hT hG hn Q' w741467 w640174 K J' B hB
  have hM := hp w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) R' w313588 w062886
    sc' (w745764.mono (by omega)) hω hT hG hn Q' hfp w640174 K J' B hB
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w005050 : (100 : ℝ) ≤ sc.G := w879478.trans sc.w935568
  have hu0 : 0 < w648824.v670591 sc 5 := by unfold w648824.v670591; exact Real.rpow_pos_of_pos (by linarith) _
  have hu1 := w909758 sc 5
  have w908112 : w648824.v670591 sc 4 ≤ w648824.v670591 sc 5 := w345579 sc 4
  have w070823 : sc.T⁻¹ ≤ w648824.v670591 sc 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := sc.T) (by linarith) (show (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5) by norm_num)
    rw [Real.rpow_neg_one] at h
    unfold w648824.v670591
    exact h
  have huG : 1 ≤ w648824.v670591 sc 5 * sc.G := by
    have h1 : 1 ≤ w648824.v670591 sc 5 * sc.T := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)] at w070823
      linarith [mul_comm sc.T (w648824.v670591 sc 5)]
    have h2 : w648824.v670591 sc 5 * sc.T ≤ w648824.v670591 sc 5 * sc.G := mul_le_mul_of_nonneg_left sc.w935568 hu0.le
    linarith
  have hΛ : (sc.G ^ 32) ^ 13 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hE.w659948
  have w410772 : sc.G ≤ sc.G ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
  have w908278 : (100 : ℝ) ≤ sc.G ^ 32 := w005050.trans w410772
  have w402884 : 1 ≤ w648824.v670591 sc 5 * sc.G ^ 32 := huG.trans (mul_le_mul_of_nonneg_left w410772 hu0.le)
  have hR₁' : R₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₁
  have hR₂' : R₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have w907017 : B₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₁
  have w461569 : B₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have w387345 := hs sc Θ hS.w076532 (le_trans (pow_le_pow_right₀ w650868 (by omega)) hS.w241964)
  have hP1 : (1 : ℝ) ≤ Θ ^ w757551 := one_le_pow₀ w650868
  have w734126 : w648824.v670591 sc 5 * (Θ ^ w757551 * Θ ^ 2) ≤ 1 := by
    rw [← pow_add]
    have : 0 ≤ Θ ^ (w757551 + 2) := by positivity
    simp only [pow_zero] at w387345
    nlinarith
  have w446405 : 0 ≤ e₁ := by obtain ⟨z, -, hz⟩ := hx; exact dist_nonneg.trans hz
  have w370146 : 0 ≤ e₂ := by obtain ⟨z, -, hz⟩ := hy; exact dist_nonneg.trans hz
  have hS0 : 0 < (sc.G ^ 32) ^ 2 + 2 * w648824.v670591 sc 5 := by positivity
  have hK : 0 < w648824.v670591 sc 5 ^ 2 / (8 * ((sc.G ^ 32) ^ 2 + 2 * w648824.v670591 sc 5)) := by positivity
  have hD := w920300.v307400.w501400.w490766 w hx hy hu0 (by linarith : R₁ + 2 * w648824.v670591 sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * w648824.v670591 sc 5)
    (by linarith : R₂ + 2 * w648824.v670591 sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * w648824.v670591 sc 5) hK sc.ω hM (by norm_num)
    (w280225.w060139 w908278 hu0 hu1 w402884 hΛ w907017 w461569)
  have hL := w280225.w319302 hS.w076532 hP1 hu0 w734126 w446405 (he₁.trans w908112) w370146 (he₂.trans w908112)
    (w603083 _) hnx (w603083 _) hny hS0
  linarith

end w920300.Filter
