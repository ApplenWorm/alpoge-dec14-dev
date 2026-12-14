module
public import P.M30493
public import P.M19812

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w920300.w771498.w361931.w622210

theorem w685373 {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (w158765 : a ≤ 1 / 2) (h : κ * (1 - a) = 1) :
    1 ≤ κ ∧ κ ≤ 2 ∧ κ - 1 ≤ 2 * a := by
  have h1 : 1 ≤ κ := by nlinarith [mul_nonneg hκ ha]
  have h2 : κ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left w158765 hκ]
  exact ⟨h1, h2, by nlinarith [mul_le_mul_of_nonneg_right h2 ha]⟩

theorem w217813 {κ X B : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hX : X ≤ B) (hB : 0 ≤ B) : κ * X ≤ 2 * B := by
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h2 hB]

theorem w179929 {κ D₀ W D' Q₁ len P y Θ : ℝ} (h1 : 1 ≤ κ) (hκ : κ - 1 ≤ 8 * (Θ ^ 9)⁻¹)
    (hΘ : 10 ≤ Θ) (heq : D₀ + W = D') (hD' : D' ≤ 2 * y * Θ ^ 2) (hy : 0 ≤ y)
    (hQ₁ : 0 ≤ Q₁) (w308160 : 0 ≤ len) (hP : 0 ≤ P) (hsum' : Q₁ + (len + 2) * P ≤ y / (100 * Θ)) :
    κ * (D₀ + W + Q₁ + len * P) + P ≤ D' + y / Θ := by
  have w423507 : 0 < Θ := by linarith
  have hQ : 0 ≤ Q₁ + len * P := add_nonneg hQ₁ (mul_nonneg w308160 hP)
  have hsum : Q₁ + len * P + P ≤ y / (100 * Θ) := by linarith
  clear hsum'
  generalize len * P = Q₂ at hQ hsum ⊢
  have w333658 : 0 ≤ y / Θ := div_nonneg hy w423507.le
  have w058858 : y / (100 * Θ) = y / Θ / 100 := by rw [div_div, mul_comm]
  rw [w058858] at hsum
  have w167226 : y / Θ ≤ y * Θ ^ 2 := by
    rw [div_le_iff₀ w423507]
    have h3 : 1 ≤ Θ ^ 2 * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hy]
  have hX : D₀ + W + Q₁ + Q₂ = D' + (Q₁ + Q₂) := by rw [← heq]; ring
  rw [hX]
  have hB : D' + (Q₁ + Q₂) ≤ 3 * y * Θ ^ 2 := by nlinarith
  have w532320 : 0 ≤ κ - 1 := by linarith
  have hs : (κ - 1) * (D' + (Q₁ + Q₂)) ≤ 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) :=
    (mul_le_mul_of_nonneg_left hB w532320).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  have w310665 : 48 * Θ ≤ Θ ^ 7 := by
    calc 48 * Θ ≤ 10 ^ 6 * Θ := by nlinarith
      _ ≤ Θ ^ 6 * Θ := by gcongr
      _ = Θ ^ 7 := by ring
  have w387345 : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) ≤ y / Θ / 2 := by
    have w009678 : (Θ ^ 2)⁻¹ * Θ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have e : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) = 24 * y * (Θ ^ 7)⁻¹ := by
      rw [show Θ ^ 9 = Θ ^ 7 * Θ ^ 2 by ring, mul_inv]
      linear_combination (24 * y * (Θ ^ 7)⁻¹) * w009678
    have hi : (Θ ^ 7)⁻¹ ≤ (48 * Θ)⁻¹ := inv_anti₀ (by positivity) w310665
    rw [e, show y / Θ / 2 = 24 * y * (48 * Θ)⁻¹ by rw [mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  nlinarith

theorem w742523 {κ ρ sM A N len s2 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ) (w630804 : 1 ≤ sM)
    (hρ : ρ ≤ Θ) (w671926 : 0 ≤ A) (hA : A ≤ 12 / 1000 * Θ ^ 2 * sM) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hs0 : 0 ≤ s2) (hs1 : s2 ≤ 1) :
    κ * (ρ * sM + N * A + len * s2) + s2 ≤ Θ ^ 3 * sM := by
  have w423507 : 0 ≤ Θ := by linarith
  have w631381 : 0 ≤ sM := by linarith
  have a1 : ρ * sM ≤ Θ * sM := mul_le_mul_of_nonneg_right hρ w631381
  have a2 : N * A ≤ 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) := mul_le_mul hN hA w671926 (by linarith)
  have a3 : len * s2 ≤ 2 * Θ * 1 := mul_le_mul hl hs1 hs0 (by linarith)
  have hB0 : 0 ≤ Θ * sM + 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) + 2 * Θ * 1 := by positivity
  have hκ := w217813 h0 h2 (show ρ * sM + N * A + len * s2 ≤ _ by linarith) hB0
  have w747348 : 1000 * (Θ * sM) ≤ Θ ^ 3 * sM := by
    have e : Θ ^ 3 * sM = Θ ^ 2 * (Θ * sM) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg w423507 w631381)
  have w583709 : Θ ≤ Θ * sM := le_mul_of_one_le_right w423507 w630804
  nlinarith

theorem w227758 {κ o N len w105579 s1 r Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1 ≤ Θ) (ho : 0 ≤ o)
    (w595136 : 0 ≤ N) (hN : N ≤ 2 * Θ) (w308160 : 0 ≤ len) (hl : len ≤ 2 * Θ) (w190203 : 0 ≤ w105579)
    (hq : 1000 * Θ * w105579 ≤ s1) (hr0 : 0 ≤ r) (hr : r ≤ 30 * w105579) :
    κ * (o + N * (100 * w105579 + r) + len * (2 * w105579)) + w105579 ≤ 2 * o + s1 := by
  have a1 : N * (100 * w105579 + r) ≤ 2 * Θ * (130 * w105579) :=
    mul_le_mul hN (by linarith) (by linarith) (by linarith)
  have a2 : len * (2 * w105579) ≤ 2 * Θ * (2 * w105579) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a3 : 0 ≤ N * (100 * w105579 + r) := mul_nonneg w595136 (by linarith)
  have w560602 : 0 ≤ len * (2 * w105579) := mul_nonneg w308160 (by linarith)
  have hB := w217813 h0 h2 (le_refl (o + N * (100 * w105579 + r) + len * (2 * w105579))) (by linarith)
  have w531508 : 1 * w105579 ≤ Θ * w105579 := mul_le_mul_of_nonneg_right hΘ w190203
  nlinarith

theorem w566494 {κ ε Z₁ Z₂ o₁ q : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hq : 0 ≤ q) (hε : ε ≤ q / 100)
    (w512847 : Z₁ + Z₂ ≤ q / 100) (ho : o₁ ≤ q / 100) : κ * (ε + Z₁ + Z₂) + o₁ ≤ q := by
  have := w217813 h0 h2 (show ε + Z₁ + Z₂ ≤ q / 50 by linarith) (by linarith)
  linarith

theorem w543771 {U N len w265582 ℓ Θ : ℝ} (hΘ : 1000 ≤ Θ) (w595136 : 0 ≤ N) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (w122429 : 0 ≤ ℓ) (hℓ : 1000000 * ℓ ≤ 3 * Θ) (hk : w265582 ≤ ℓ) :
    U - Θ ^ 3 ≤ U - (N * (w265582 + 50 * ℓ) + len * (10 * ℓ)) - 10 * ℓ := by
  have w423507 : 0 ≤ Θ := by linarith
  have a1 : N * (w265582 + 50 * ℓ) ≤ N * (51 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) w595136
  have a2 : N * (51 * ℓ) ≤ 2 * Θ * (51 * ℓ) := mul_le_mul_of_nonneg_right hN (by linarith)
  have a3 : len * (10 * ℓ) ≤ 2 * Θ * (10 * ℓ) := mul_le_mul_of_nonneg_right hl (by linarith)
  have w560602 : Θ * (1000000 * ℓ) ≤ Θ * (3 * Θ) := mul_le_mul_of_nonneg_left hℓ w423507
  have w531508 : Θ * Θ * 1000 ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_left hΘ (mul_nonneg w423507 w423507)
  have w142267 : Θ * 1 ≤ Θ * Θ := mul_le_mul_of_nonneg_left (by linarith) w423507
  nlinarith

theorem w253187 {κ δ N len o s1 o₁ r w127790 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ)
    (hδ : 0 ≤ δ) (ho : 0 ≤ o) (w595136 : 0 ≤ N) (hN : N ≤ 2 * Θ) (w308160 : 0 ≤ len) (hl : len ≤ 2 * Θ)
    (hs0 : 0 ≤ s1) (hs : s1 ≤ o₁) (hr0 : 0 ≤ r) (hr : r ≤ 100 * o₁) (hη : 0 ≤ w127790) :
    κ * (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * w127790) + len * o₁) + o₁ ≤
      2 * δ + Θ ^ 6 * (o + o₁ + w127790) := by
  have w423507 : 0 ≤ Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have ho₁ : 0 ≤ o₁ := le_trans hs0 hs
  have hI0 : 0 ≤ 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * w127790 := by positivity
  have hI : 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * w127790 ≤ 100 * o + 130 * o₁ + Θ ^ 4 * w127790 := by
    linarith
  have a1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
  have a2 : len * o₁ ≤ 2 * Θ * o₁ := mul_le_mul_of_nonneg_right hl ho₁
  have a3 := mul_nonneg w595136 hI0
  have w560602 : 0 ≤ len * o₁ := mul_nonneg w308160 ho₁
  have hB := w217813 h0 h2
    (le_refl (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * w127790) + len * o₁)) (by linarith)
  have w353047 : (1000 : ℝ) ≤ Θ ^ 5 := by
    calc (1000 : ℝ) ≤ Θ := hΘ
      _ = Θ * 1 ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr
      _ = Θ ^ 5 := by ring
  have w456038 : 1000 * Θ ≤ Θ ^ 6 := by
    calc 1000 * Θ ≤ Θ ^ 5 * Θ := mul_le_mul_of_nonneg_right w353047 w423507
      _ = Θ ^ 6 := by ring
  have w475049 : 4 * Θ ^ 5 ≤ Θ ^ 6 := by
    calc 4 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Θ ^ 6 := by ring
  nlinarith [mul_le_mul_of_nonneg_right w456038 ho, mul_le_mul_of_nonneg_right w456038 ho₁,
    mul_le_mul_of_nonneg_right w475049 hη, mul_le_mul_of_nonneg_right w650868 ho₁]

theorem w719677 {Θ : ℝ} (hΘ : 10 ≤ Θ) : Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Θ := by
  have w667311 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 := mul_le_mul_of_nonneg_left w667311.le (by linarith : (0 : ℝ) ≤ Θ + 2)
  calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = Θ := Real.sqrt_sq (by linarith)

theorem w708902 {s z ℓ Θ : ℝ} (hs : 0 ≤ s) (hz : z ≤ Θ) (hΘ : 0 ≤ Θ) (w122429 : 0 ≤ ℓ)
    (hℓ : 1000000 * ℓ ≤ 3 * Θ) : 2000 * (s * z) * (2 * ℓ) ≤ 12 / 1000 * Θ ^ 2 * s := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hs) w122429
  have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hs hΘ)
  nlinarith [h1, h2]

end w920300.w771498.w361931.w622210

namespace w920300.w771498.w361931
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w665743 w920300.w771498

set_option maxHeartbeats 800000 in
theorem w398262 (w809109 w229224 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * w809109 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : w178017} {sc : w816080} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : w369613 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : w487459 w809109 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * w216018 Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (w330231 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) +
      L.sum * w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ) (Θ ^ (-c₁) / 4)
        (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      w330231 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (v924429 w809109 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ w809109 * (Real.sqrt (w325261 (w494796 sc G (w320304 w809109 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (v924429 w809109 h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)) := by
  intro κ hκ
  have hc' : 1000000 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1) ≤ c := by norm_num at hc; omega
  have hce : 10 ^ 6 * (w809109 + ⌈c₁⌉₊ + 1) ≤ c := le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  obtain ⟨hK0, w362621, w275155, w734978⟩ := w392764 w809109 c₁ hc₁ c hce F
  have w424907 : 1000000 ≤ c := by omega
  have w833170 : (1000000 : ℝ) ≤ c := by exact_mod_cast w424907
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := F.w076532
  have w261925 : (1000 : ℝ) ≤ Θ := by linarith
  have w210513 : (10 : ℝ) ≤ Θ := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hℓ : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right w833170 w565757) F.w063906
  have w595136 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have w105442 : (L.sum : ℝ) ≤ 2 * Θ := F.w880545
  have w308160 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hl : (L.length : ℝ) ≤ 2 * Θ := le_trans F.w417895 F.w880545
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782 : (1 : ℝ) ≤ sc.T ^ 3).trans (F.T_pow 3 (by omega))
  have hh : (0 : ℝ) ≤ h := by linarith
  have w671688 : 1000 * Θ ≤ sc.T := by
    calc 1000 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right w261925 w423507.le
      _ = Θ ^ 2 := by ring
      _ ≤ sc.T := F.w241964 2 (by omega)
  have w414016 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := by ring
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left w857782 w404670.le
      _ = sc.T ^ 2 := by ring
  have htT : sc.T ^ 2 ≤ (v924429 w809109 h Θ : ℝ) := by
    refine le_trans ?_ F.w115822
    rw [le_div_iff₀ (by positivity)]
    calc sc.T ^ 2 * Θ ^ (4 * w809109 + 10) ≤ sc.T ^ 2 * sc.T :=
          mul_le_mul_of_nonneg_left (F.w241964 _ (by omega)) (by positivity)
      _ = sc.T ^ 3 := by ring
      _ ≤ h := F.T_pow 3 (by omega)
  have w944431 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ w404670 w414016
  have w457661 : sc.T⁻¹ ≤ o₁ sc := by
    show sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hθ : ((w216018 Θ : ℝ≥0) : ℝ) = (Θ ^ 10)⁻¹ := by
    have w754179 : Θ ^ (10 : ℝ) = Θ ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast Θ 10
    unfold w216018
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg w423507.le _), Real.rpow_neg w423507.le, w754179]
  have w089285 : Θ * (Θ ^ 10)⁻¹ = (Θ ^ 9)⁻¹ := by
    rw [show Θ ^ 10 = Θ * Θ ^ 9 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ w423507.ne', one_mul]
  have ha0 : 0 ≤ 2 * (L.sum : ℝ) * (w216018 Θ : ℝ) := by positivity
  have ha : 2 * (L.sum : ℝ) * (w216018 Θ : ℝ) ≤ 4 * (Θ ^ 9)⁻¹ := by
    rw [hθ]
    calc 2 * (L.sum : ℝ) * (Θ ^ 10)⁻¹ ≤ 2 * (2 * Θ) * (Θ ^ 10)⁻¹ := by gcongr
      _ = 4 * (Θ * (Θ ^ 10)⁻¹) := by ring
      _ = 4 * (Θ ^ 9)⁻¹ := by rw [w089285]
  have w004267 : (Θ ^ 9)⁻¹ ≤ 1 / 100 := by
    have w715732 : (100 : ℝ) ≤ Θ ^ 9 := by
      calc (100 : ℝ) ≤ 10 ^ 9 := by norm_num
        _ ≤ Θ ^ 9 := by gcongr
    rw [one_div]; exact inv_anti₀ (by norm_num) w715732
  obtain ⟨w578897, w053627, w809222⟩ := w622210.w685373 (NNReal.coe_nonneg κ) ha0 (by linarith) hκ
  have w181692 : (κ : ℝ) - 1 ≤ 8 * (Θ ^ 9)⁻¹ := by linarith
  have w336326 : (0 : ℝ) ≤ κ := NNReal.coe_nonneg κ
  refine ⟨le_trans w053627 (by linarith), w578897, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.env.w174030.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  ·
    have w387727 : η ≤ 1 / 100 := by
      refine F.w551512.trans ?_
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)
        _ = Θ⁻¹ := Real.rpow_neg_one Θ
        _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have w394628 : (m : ℝ) ≤ Θ := by
      have w400513 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc (m : ℝ) = m * 1 := by ring
        _ ≤ m * m := mul_le_mul_of_nonneg_left w400513 (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 := by ring
        _ ≤ Θ := F.w378180
    have w557973 := w344647 hh F.w890138 w387727 H.w247121 H.w079639 H.w174030 F.w938900 H.w261260 H.w435526 w650868 w394628
    have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
    have hP0 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ w646872))
    have w745764 : w330231 h η m f e' (E + 1 / Θ) =
        w330231 h η m f e' E + h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Θ := by
      unfold w330231; ring
    rw [w745764]
    exact w622210.w179929 w578897 w181692 w210513 w557973.1 (w557973.2.2.1.trans_eq (by ring)) (by positivity)
      (mul_nonneg w595136 hK0) w308160 hP0 w362621
  ·
    have w646646 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
    have w630804 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [F.w313133])
    have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) ≤ 12 / 1000 * Θ ^ 2 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [Real.sqrt_mul w646646, Real.log_pow]
      push_cast
      exact w622210.w708902 (Real.sqrt_nonneg _) (w622210.w719677 w210513) w423507.le
        w565757 hℓ
    have w671926 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ w857782))
    have hs1 : (sc.T ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ one_pos (one_le_pow₀ w857782 : (1 : ℝ) ≤ sc.T ^ 2)
    exact w622210.w742523 w336326 w053627 w261925 w630804 H.w462804 w671926 hA w105442 hl (by positivity) hs1
  ·
    have hq : 1000 * Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := by
      rw [show (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ by rw [sq, mul_inv]]
      calc 1000 * Θ * (sc.T⁻¹ * sc.T⁻¹) ≤ sc.T * (sc.T⁻¹ * sc.T⁻¹) :=
            mul_le_mul_of_nonneg_right w671688 (by positivity)
        _ = sc.T⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ w404670.ne', one_mul]
    have hr : 30 / (v924429 w809109 h Θ : ℝ) ≤ 30 * (sc.T ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) htT) (by norm_num)
    exact w622210.w227758 w336326 w053627 w650868 H.w690389 w595136 w105442 w308160 hl (by positivity) hq
      (by positivity) hr
  ·
    have hε : ε ≤ Θ ^ (-c₁) / 100 := by
      refine le_trans H.w421817 ?_
      have hcc : c₁ + 1 ≤ (c : ℝ) := by
        have h1 : ((⌈c₁⌉₊ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈c₁⌉₊ + 1 ≤ c)
        push_cast at h1
        linarith [Nat.le_ceil c₁]
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-c₁ + -1) := Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)
        _ = Θ ^ (-c₁) * Θ⁻¹ := by rw [Real.rpow_add w423507, Real.rpow_neg_one]
        _ ≤ Θ ^ (-c₁) / 100 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith))
            (Real.rpow_nonneg w423507.le _)
    exact w622210.w566494 w336326 w053627 (Real.rpow_nonneg w423507.le _) hε w275155 w734978
  ·
    have w532320 : (0 : ℝ) < w320304 w809109 Θ := lt_of_lt_of_le (by positivity) F.w354613
    have w602379 : (w320304 w809109 Θ : ℝ) ≤ sc.T := by
      refine le_trans F.w470813 ?_
      calc 2 * ((Θ ^ 4) ^ w809109 * Θ ^ 20) ≤ Θ * Θ ^ (4 * w809109 + 20) := by
            rw [← pow_mul, ← pow_add]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ (4 * w809109 + 21) := by ring
        _ ≤ sc.T := F.w241964 _ (by omega)
    exact w622210.w543771 w261925 w595136 w105442 hl w565757 hℓ (Real.log_le_log w532320 w602379)
  ·
    intro δ' w472162
    have w715732 : 100 / (v924429 w809109 h Θ : ℝ) ≤ 100 * o₁ sc := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) htT).trans (w944431.trans w457661))
        (by norm_num)
    exact w622210.w253187 w336326 w053627 w261925 w472162 H.w690389 w595136 w105442 w308160 hl
      (inv_nonneg.mpr w404670.le) w457661 (by positivity) w715732 (Real.sqrt_nonneg η)

end w920300.w771498.w361931
