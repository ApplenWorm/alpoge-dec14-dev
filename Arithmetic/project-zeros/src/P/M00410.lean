module
public import P.M84657
public import P.M97516
public import P.M23400
public import P.M33738
public import P.M01764

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w438543 (P₁ P₂ P₃ P₄ : ℕ) : P₁ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₂ ≤ P₁ + P₂ + P₃ + P₄ ∧
    P₃ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₄ ≤ P₁ + P₂ + P₃ + P₄ := by omega

theorem w161417 {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem w417547 {x u v a b : ℝ} (hx : 1 ≤ x) (hu : u ≤ x ^ a) (w961853 : 0 ≤ v) (w573381 : v ≤ x ^ 2)
    (hab : a + 2 ≤ b) : u * v ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc u * v ≤ x ^ a * x ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact mul_le_mul hu w573381 w961853 (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a + 2) := (Real.rpow_add hx0 _ _).symm
    _ ≤ x ^ b := w161417 hx hab

set_option maxHeartbeats 800000 in
theorem w953440 (hH : w416668) (hP : w932320) (hG : w098909) (hC : w226608) : w850815 := by
  obtain ⟨w761722, cp, hcp, hP1⟩ := hP
  obtain ⟨w561660, C₃, w821773⟩ := hC
  obtain ⟨c₂, cG, w560667, w417284⟩ := w135409 hG (max C₃ 0)
  obtain ⟨c₂', w667526, -, w688451⟩ := w135409 hG 1
  obtain ⟨c₄, w943554⟩ := w075593
  obtain ⟨w833587, w146387⟩ := w075200 hH
  obtain ⟨ce, hce⟩ : ∃ ce : ℕ, ce = w761722 + w561660 + cG + w667526 + c₄ + w833587 + 20 := ⟨_, rfl⟩
  obtain ⟨cS, w925076, w592612⟩ := w146387 ce (by omega)
  intro β₀ hβ₀ w183792
  obtain ⟨c₁, cr, CC, hc₁, w652731, w221389⟩ := w821773 ce (by omega) β₀ cp hβ₀ w183792 hcp
  obtain ⟨CP, hP2⟩ := hP1 ce (by omega) (4 * c₂) (4 * c₂ / Real.log 2) (cG + cS)
    (div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  refine ⟨c₁, 2 * max (max CC 0 * (max CP 0 + 2) + 2) 0 + 2, hc₁, ?_⟩
  intro ϑ δ w370961 hδ A
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 6 * (⌈A⌉₊ + 1) := ⟨_, rfl⟩
  have w292120 : 6 ≤ K := by omega
  have w239635 : (6 : ℝ) ≤ K := by exact_mod_cast w292120
  have hAK : A + 1 ≤ (K : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈A⌉₊ + 1 ≤ K)
    push_cast at h2
    linarith
  obtain ⟨A', w878833, -, w234689⟩ := w221389 ϑ (K * max c₂' 0 / Real.log 2 + 1) (K * c₂') (w667526 + cS) w370961
  obtain ⟨w878960, -, w169846⟩ := hP2 ϑ (A' + 1) w370961
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ,
      h₀ = max (max w878960 w878833) (max ((K : ℝ) * ((cG + w667526 : ℕ) : ℝ) + 1) (2 * A' + 60)) := ⟨_, rfl⟩
  have w320927 : w878960 ≤ h₀ := by rw [hh₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have w535711 : w878833 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have w757057 : (K : ℝ) * ((cG + w667526 : ℕ) : ℝ) + 1 ≤ h₀ := by
    rw [hh₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have w319048 : 2 * A' + 60 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have w942395 : 1 ≤ h₀ := (le_add_of_nonneg_left (by positivity)).trans w757057
  refine ⟨h₀, by linarith, ?_⟩
  intro a
  obtain ⟨a₁, w262014, w368823⟩ := w169846 a
  obtain ⟨w046811, w943180⟩ : ∃ w046811 : ℝ, w046811 = max (max a a₁) (3 * K) := ⟨_, rfl⟩
  obtain ⟨w134061, w591178, w726338⟩ := w234689 w046811
  obtain ⟨a₄, w350645⟩ : ∃ a₄ : ℝ, a₄ = max w134061 (3 * K) + 1 := ⟨_, rfl⟩
  obtain ⟨w243174, haM⟩ : ∃ w243174 : ℝ, w243174 = max a₁ w134061 + 2 := ⟨_, rfl⟩
  have w682552 : a ≤ w046811 := by rw [w943180]; exact (le_max_left _ _).trans (le_max_left _ _)
  have w356590 : a₁ ≤ w046811 := by rw [w943180]; exact (le_max_right _ _).trans (le_max_left _ _)
  have w541363 : 3 * (K : ℝ) ≤ w046811 := by rw [w943180]; exact le_max_right _ _
  have w523055 : w134061 + 1 ≤ a₄ := by rw [w350645]; linarith [le_max_left w134061 (3 * (K : ℝ))]
  have w239791 : 3 * (K : ℝ) ≤ a₄ := by rw [w350645]; linarith [le_max_right w134061 (3 * (K : ℝ))]
  have w028250 : a₁ + 2 ≤ w243174 := by rw [haM]; linarith [le_max_left a₁ w134061]
  have w289950 : w134061 + 2 ≤ w243174 := by rw [haM]; linarith [le_max_right a₁ w134061]
  obtain ⟨w430135, w645461⟩ : ∃ w430135 : ℕ, w430135 =
      w925076 * (ce + (w262014 + w591178 + c₄) + (cG + w667526) + cS + K + ⌈a⌉₊ + ⌈w243174⌉₊ + ⌈h₀⌉₊ + 1) +
        1000 * (⌈A'⌉₊ + ⌈w046811⌉₊ + cG + cS + 20) + 1000 * (⌈a₄⌉₊ + w667526 + cS + 3 * K + 20) +
        c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := ⟨_, rfl⟩
  obtain ⟨w493792, w208920, w642030, w933910⟩ := w645461 ▸ w438543
    (w925076 * (ce + (w262014 + w591178 + c₄) + (cG + w667526) + cS + K + ⌈a⌉₊ + ⌈w243174⌉₊ + ⌈h₀⌉₊ + 1))
    (1000 * (⌈A'⌉₊ + ⌈w046811⌉₊ + cG + cS + 20)) (1000 * (⌈a₄⌉₊ + w667526 + cS + 3 * K + 20))
    (c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1))
  refine ⟨3 * a₄ + 10, w430135, ?_⟩
  intro B
  obtain ⟨x₁, hx₁⟩ := w368823 B
  obtain ⟨x₂, hx₂⟩ := w726338 B
  obtain ⟨x₃, hx₃⟩ := w592612 (w262014 + w591178 + c₄) (cG + w667526) K (by omega) ϑ h₀ a w243174 w370961 w757057 w430135 w493792 B
  obtain ⟨x₄, w198760⟩ := w156693 C₃ c₂ cG cS w417284 CP ϑ A' w046811 h₀ w430135 w370961 (by linarith) w319048 w208920 B
  obtain ⟨w946586, w016719⟩ := w448274 c₂ CP ϑ w370961
  obtain ⟨x₅, w694310⟩ := w358181 c₂' w667526 cS w688451 ϑ A a₄ (2 * max CC 0) K w430135 w370961 w292120 hAK w239791 w642030 B
  obtain ⟨x₆, w160290⟩ := w943554 A a₄ ce cS w430135 (by omega) w933910 B
  obtain ⟨x₈, w747035⟩ := w878222
  obtain ⟨x₇, w042713⟩ := w483315 (max CC 0 * (max CP 0 + 2) + 2) δ ϑ β₀ B hδ w370961 hβ₀ w183792
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) (max (max w946586 x₅) (max x₆ (max x₇ (max x₈ 100)))), ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hx1, hx2⟩, hx3, w501123⟩, ⟨w158936, w238005⟩, w273365, w982738, w418287, w117650⟩ := hx
  have w132172 : (1 : ℝ) ≤ x := by linarith only [w117650]
  have hx0 : (0 : ℝ) < x := by linarith only [w117650]
  have w246520 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, w117650]
  have w458178 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have w492019 : η ≤ 1 / 100 := by
    have h1 : x ^ (-h₀) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w132172 (by linarith only [w942395])
    have h2 : x ^ (-1 : ℝ) ≤ 1 / 100 := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) w117650
    linarith only [hη₂, h1, h2]
  have w341484 : (1 : ℝ) ≤ n := (Real.one_le_rpow w132172 w370961.le).trans hn₁
  have hn1 : 1 ≤ n := by exact_mod_cast w341484
  have hnx : (n : ℝ) ≤ x := hn₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le w132172 (by norm_num : (0.95 : ℝ) ≤ 1))
  have hn2 : (n : ℝ) + 1 ≤ x ^ 2 := by
    have : x + 1 ≤ x ^ 2 := by nlinarith only [w117650]
    linarith only [this, hnx]
  have w069916 : η ≤ x ^ (-w878960) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le w132172 (by linarith only [w320927]))
  have w564544 : η ≤ x ^ (-w878833) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le w132172 (by linarith only [w535711]))
  have w884627 : x ^ (-w046811) ≤ η := (Real.rpow_le_rpow_of_exponent_le w132172 (by linarith only [w682552])).trans hη₁
  obtain ⟨m, Λ, w768789, w951392, iN, f, G, e₀, w672386, hmn, w716797, hPl, hfm, hΛ, w827160, w860476, he₀, w755951⟩ :=
    hx₁ x hx1 η hη₁ w069916 n hn₁ hn₂
  obtain ⟨G', hG'⟩ : ∃ G' : ℕ, G' = ⌈(K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x⌉₊ := ⟨_, rfl⟩
  have w961853 : 0 ≤ (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (Real.log_nonneg (by norm_num))) (by linarith only [w246520])
  have w355277 : (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x ≤ G' := by rw [hG']; exact Nat.le_ceil _
  have w621891 : (G' : ℝ) ≤ ((K : ℝ) * max c₂' 0 / Real.log 2 + 1) * Real.log x := by
    have := Nat.ceil_lt_add_one w961853
    rw [hG']; linarith only [this, w246520]
  have w986608 : (Fintype.card Λ : ℝ) ≤ x ^ w046811 := hΛ.trans (Real.rpow_le_rpow_of_exponent_le w132172 w356590)
  have w245098 := w016719 x w158936 n hn₁ hn₂ m G e₀ hmn w860476 he₀
  obtain ⟨side, hs1, w344415, r, N, M', g, k₀, w052785, w057126, hrn, hN, hM', hNM, hgr, w948687, hk₀, w324407, w731111, w749115,
    w856139, w734784⟩ := hx₂ x hx2 η w884627 w564544 n hn₁ hn₂ m Λ f e₀ G G' w672386 hmn w986608 w716797 hPl hfm w245098 w621891
  have hr1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos w652731 (by linarith only [w341484])) w057126
    have w918091 : 0 < r := by exact_mod_cast h0
    omega
  have w732782 : (w052785 : ℝ) ≤ x ^ 2 := by
    have h1 : (w052785 : ℝ) ≤ ((w052785 + (G' + 1) * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith only [h1, w856139, w747035 x w418287 n hn₂]
  have w221939 := w184950 β₀ η n r N g k₀ hrn hgr w731111
  have w259061 : ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ :=
    hNM.trans (Real.rpow_le_rpow_of_exponent_le w132172 (by linarith only [w523055]))
  refine ⟨N, M', fun t k => g t (k + k₀), hN, hM', ?_, w221939.1, by rw [w221939.2]; exact w749115, ?_⟩
  · have h1 : ((N * n * M' : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * n := by push_cast; ring
    rw [h1]
    exact w417547 w132172 hNM (Nat.cast_nonneg _) (by linarith only  [hn2])
      (by linarith only [w523055, w239791, w239635])
  · intro q _ w094685 w423175 w sc h hS J
    obtain ⟨sc', hn', hT', hY', w681963, w889606, hSE, w254762, w108215, hTY, w881476, w556666, hSup, w922695⟩ :=
      hx₃ x hx3 η hη₁ hη₂ n hn₁ hn₂ w sc h hS k₀ hk₀ w324407
    have w977229 : x ^ w430135 ≤ sc'.T := by rw [hT']; exact w254762
    have w746639 : 0 < Real.log sc'.Y := by rw [hY']; exact w108215
    have w110060 : Real.log sc'.T ≤ Real.log sc'.Y := by rw [hT', hY']; exact hTY
    have hYB' : Real.log sc'.Y ≤ B * Real.log x := by rw [hY']; exact w881476
    obtain ⟨w612965, w642382⟩ := w755951 w sc' (h * Real.exp (-(k₀ * η))) (hSE w262014 (by omega)) hn'
    have w520164 : (n : ℝ) ^ 4 ≤ x ^ K :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 4).trans (pow_le_pow_right₀ w132172 (by omega))
    have w432594 : ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) ≤ x ^ w243174 := by
      push_cast
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact w417547 w132172 hΛ (by positivity) (by linarith only [hm, hn2]) (by linarith only [w028250])
    have w251119 := w556666 cG (by omega) _ le_rfl w520164 _ w432594
    obtain ⟨E₁, ρ₁, w443317, ε₁, U₁, δ₁, w361488, w991926, w236102, w784983, hU₁, hε₁, ho₁, hδ₁, w922966⟩ :=
      w198760 x w501123 η w458178 hη₂ n hn₁ hn₂ w sc' _ hn' w977229 w746639 w110060 hYB' hSup m Λ f G e₀ side hmn w716797 hfm w986608
        w827160 w860476 he₀ w612965 hs1 w344415 w251119 w642382
    obtain ⟨w827109, w585815⟩ := w734784 w sc' (h * Real.exp (-(k₀ * η))) E₁ ρ₁ w443317 ε₁
      (3 * sc'.n * Real.log sc'.Y) U₁ δ₁ (hSE w591178 (by omega)) hn'
    obtain ⟨S₂⟩ := w585815 w361488 w236102 w784983 rfl hU₁ hε₁ ho₁ hδ₁ w922966
    have hL : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (Real.log_nonneg w341484)
    have w477415 : 0 ≤ max CC 0 := le_max_right _ _
    have w484161 : 0 ≤ max CP 0 := le_max_right _ _
    have hS0 : 0 ≤ E₁ + n ^ 2 * Real.log n := by linarith only [w361488, hL]
    have w555781 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith only [w341484])).trans (by linarith only [])
    have w452441 : (n : ℝ) ^ 2 * Real.log n ≤ n ^ 3 := by
      have := mul_le_mul_of_nonneg_left w555781 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      calc (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * n := this
        _ = (n : ℝ) ^ 3 := by ring
    have w131366 : CC * (E₁ + n ^ 2 * Real.log n) ≤ 2 * max CC 0 * n ^ 3 :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * (2 * n ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [w236102, w452441]) w477415
        _ = 2 * max CC 0 * n ^ 3 := by ring
    have w138088 : ((Fintype.card (Fin N × Fin M') * (r + 1) : ℕ) : ℝ) ≤ x ^ w243174 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have h1 : ((N * M' * (r + 1) : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by push_cast; ring
      rw [h1]
      exact w417547 w132172 hNM (by positivity) (by linarith only [hr, hn2]) (by linarith only [w289950])
    have w826919 := w556666 w667526 (by omega) _ w520164 le_rfl _ w138088
    obtain ⟨w056248, E, ρ, o, ε, w220735, w609896, w076856, w400209, w952345, w401770, w538380, w116903, w939206, hε0, w120135, ⟨S₃⟩⟩ :=
      w694310 x w238005 η w458178 n hn₁ hn₂ w sc' _ hn' w977229 w746639 w110060 hYB' hSup q w094685 w423175 r N M' g w052785 G' _ hrn hN hM'
        w948687 hgr w259061 w856139 w355277 w827109 w131366 w826919 S₂
    have w186666 : 1 ≤ w430135 := by omega
    have w879478 : (100 : ℝ) ≤ sc.T := by
      have := pow_le_pow_right₀ w132172 w186666
      rw [pow_one] at this; linarith only [this, hS.w487912, w117650]
    have w767044 : 0 < h := lt_of_lt_of_le (pow_pos (by linarith only [w879478]) _) hS.w712866
    have w173905 := w160290 x w273365 η w458178 w492019 n hn1 hn₂ w sc sc' h k₀ hS hk₀ w324407 hn' hT' hY' w681963 w889606
      (hSE c₄ (by omega)) hSup w922695 q w094685 w423175 r N M' g w052785 w056248 w667526 E ρ o ε _ _ hr1 hrn hN hM' w732782 w259061 w948687
      hgr (by rw [← hT']; exact w827109) (by rw [← hT']; exact w220735) (by rw [← hT']; exact w609896) w076856 w952345 w401770 w538380 w116903
      (by rw [← hT']; exact w939206) hε0 w120135 le_rfl le_rfl S₃ J
    have w036682 : CC * (E₁ + n ^ 2 * Real.log n) ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [w991926]) w477415
    have w978027 : max (CC * (E₁ + n ^ 2 * Real.log n)) 0 ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      max_le w036682 (mul_nonneg w477415 (add_nonneg (mul_nonneg (by linarith only [w484161]) hL) zero_le_one))
    have w152082 : E ≤ (max CC 0 * (max CP 0 + 2) + 2) * n ^ 2 * Real.log n + (max CC 0 * (max CP 0 + 2) + 2) := by
      linarith only [w400209, w978027, mul_nonneg w477415 hL, mul_nonneg w477415 w484161, hL, w477415]
    have hnum := w042713 x w982738 η w458178 w492019 n hn₁ hn₂ sc.T h q r N M' g k₀ w052785 w056248 E w879478 (hTY.trans w881476) w767044
      hk₀ w324407 hrn hN hM' hgr w731111 w094685 (by rw [← hT']; exact w609896) w152082
    exact fun X hX => w178017.v090508.mono w (w173905 X hX) le_rfl hnum le_rfl

end w920300.w665743
