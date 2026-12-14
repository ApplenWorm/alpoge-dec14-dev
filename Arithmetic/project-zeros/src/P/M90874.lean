module
public import P.M53687
public import P.M24607
public import P.M71399
public import P.M49546
public import P.M86764
public import P.M35476
public import P.M60676
public import P.M49757
public import P.M89618
public import P.M71517
public import P.M02033
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

private theorem w409104 {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} (hT : (100 : ℝ) ≤ sc.T)
    (w813904 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl w776805 σ : Type} [Fintype σ] {e : w561867 Pl w776805 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : w780015 c' sc g e st m l L q₀ N Q H) :
    w780015 c sc g e st m l L q₀ N Q H := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w236722 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ w857782 hcc
  have w971392 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w813904 hcc
  refine { h with w265841 := fun α => ?_, w118401 := fun α => ?_, w311812 := fun α => ?_, w833329 := fun π => ?_ }
  · have h1 := h.w265841 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.w118401 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.w311812 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.w833329 π
    have hH : 0 ≤ H := le_trans zero_le_one h.w587268
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

private theorem w415417 {c : ℕ} (hc : 1 ≤ c) {sc : w816080} {g : w566519} (hR : w111917 c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (w813904 : Real.log (g.β * sc.T) ≤ Θ) (w981415 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w879478
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
    linarith
  have w320978 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨w879478, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.w498222
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.w620384
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have w417284 : (1 : ℝ) ≤ sc.G := le_trans w857782 sc.w935568
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha w417284) w857782
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

private theorem w124611 {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

private theorem w129866 {k σ S Dg w086941 ny w924442 T w030644 w694046 Φ w166801 M w809109 hi ϖ w223391 w277312 : ℝ}
    (w578897 : 1 ≤ k) (hσ : 1 ≤ σ) (hT : 0 < T) (w857782 : 1 ≤ T) (hM : 1 ≤ M) (w914672 : 0 ≤ w277312) (w234552 : w277312 ≤ M) (w447567 : σ ≤ w223391)
    (hhi : 0 ≤ hi) (hϖ : 0 ≤ ϖ) (w916902 : 0 ≤ w809109) (w758833 : 0 ≤ w030644) (w380669 : 0 ≤ w694046) (w155282 : w030644 ≤ Φ) (w082353 : w694046 ≤ Φ)
    (w133111 : 1 ≤ Φ) (w140745 : (14 * w809109 + 4) * Φ ≤ w166801)
    (w974735 : w086941 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + w694046 * M * (hi ^ 2 + M * k ^ 2 * w223391 + k ^ 2 * σ ^ 2 / T))
    (hcs : ny ≤ S + T⁻¹)
    (w800715 : k * σ * S - Dg - (w809109 * w030644 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * w277312) + k * σ * T⁻¹) ≤ w924442) :
    w086941 + (k * σ) ^ 2 * ny - 2 * (k * σ) * w924442 ≤
      w166801 * M * (k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * w223391 + k ^ 2 * σ ^ 2 / T) := by
  have w532320 : 0 ≤ k := by linarith
  have w732630 : 0 ≤ σ := by linarith
  have hA : 0 ≤ k * σ := mul_nonneg w532320 w732630
  have w646646 : 0 ≤ M := by linarith
  have w120671 : 0 ≤ Φ := le_trans w758833 w155282
  have hb₁ : 0 ≤ k * hi * σ * ϖ := by positivity
  have hb₂ : 0 ≤ hi ^ 2 := sq_nonneg _
  have w201998 : 0 ≤ w223391 := le_trans w732630 w447567
  have w877967 : 0 ≤ M * k ^ 2 * w223391 := by positivity
  have w207071 : 0 ≤ k ^ 2 * σ ^ 2 / T := by positivity
  have hT' : k ^ 2 * σ ^ 2 / T = (k * σ) ^ 2 * T⁻¹ := by rw [div_eq_mul_inv]; ring
  have w074880 : k * σ * (k * σ * T⁻¹) = k ^ 2 * σ ^ 2 / T := by rw [hT']; ring
  obtain ⟨E, hE⟩ : ∃ E, E = w809109 * w030644 * (M * (hi * ϖ + k) + (k + 1) * 2 * w277312) := ⟨_, rfl⟩
  obtain ⟨w209888, w303042⟩ : ∃ w209888, w209888 = w809109 * w030644 * ((k + 1) * (σ / T ^ 2) * w277312) := ⟨_, rfl⟩
  have hsplit : w809109 * w030644 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * w277312) = E + w209888 := by rw [hE, w303042]; ring
  rw [hsplit] at w800715
  have e1 : (k * σ) ^ 2 * ny ≤ (k * σ) ^ 2 * S + k ^ 2 * σ ^ 2 / T := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg (k * σ))
    rw [hT']
    linarith [this, show (k * σ) ^ 2 * (S + T⁻¹) = (k * σ) ^ 2 * S + (k * σ) ^ 2 * T⁻¹ by ring]
  have e2 : 2 * (k * σ) * (k * σ * S - Dg - (E + w209888 + k * σ * T⁻¹)) ≤ 2 * (k * σ) * w924442 :=
    mul_le_mul_of_nonneg_left w800715 (by positivity)
  have w376330 : 2 * (k * σ) * (k * σ * S - Dg - (E + w209888 + k * σ * T⁻¹)) =
      2 * ((k * σ) ^ 2 * S) - 2 * (k * σ) * Dg - 2 * (k * σ) * E - 2 * (k * σ) * w209888 - 2 * (k ^ 2 * σ ^ 2 / T) := by
    rw [← w074880]; ring
  have e0 : k ^ 2 * σ ^ 2 * S = (k * σ) ^ 2 * S := by ring
  have w614099 : 2 * k * σ * Dg = 2 * (k * σ) * Dg := by ring
  have h1 : w086941 + (k * σ) ^ 2 * ny - 2 * (k * σ) * w924442 ≤
      w694046 * M * (hi ^ 2 + M * k ^ 2 * w223391 + k ^ 2 * σ ^ 2 / T) + 3 * (k ^ 2 * σ ^ 2 / T) + 2 * (k * σ) * E +
        2 * (k * σ) * w209888 := by
    linarith
  have h2b : 2 * (k * σ) * w209888 ≤ 4 * w809109 * Φ * M * (k ^ 2 * σ ^ 2 / T) := by
    have w836543 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w857782
    have eT : σ / T ^ 2 = σ / T * T⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, pow_two, mul_inv]; ring
    have hq : σ / T ^ 2 ≤ σ / T := by
      rw [eT]; exact mul_le_of_le_one_right (div_nonneg w732630 hT.le) w836543
    have f1 : (k + 1) * (σ / T ^ 2) * w277312 ≤ (2 * k) * (σ / T) * M :=
      mul_le_mul (mul_le_mul (by linarith) hq (by positivity) (by positivity)) w234552 w914672 (by positivity)
    have f2 : k * σ * ((2 * k) * (σ / T) * M) = 2 * M * (k ^ 2 * σ ^ 2 / T) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have w207706 : 2 * (k * σ) * w209888 ≤ 2 * w809109 * w030644 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by
      calc 2 * (k * σ) * w209888 = 2 * w809109 * w030644 * (k * σ * ((k + 1) * (σ / T ^ 2) * w277312)) := by rw [w303042]; ring
        _ ≤ 2 * w809109 * w030644 * (k * σ * ((2 * k) * (σ / T) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hA) (by positivity)
        _ = 2 * w809109 * w030644 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by rw [f2]
    have w816711 := mul_le_mul_of_nonneg_left w155282 (by positivity : (0 : ℝ) ≤ 4 * w809109 * M * (k ^ 2 * σ ^ 2 / T))
    calc 2 * (k * σ) * w209888 ≤ 2 * w809109 * w030644 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := w207706
      _ = (4 * w809109 * M * (k ^ 2 * σ ^ 2 / T)) * w030644 := by ring
      _ ≤ (4 * w809109 * M * (k ^ 2 * σ ^ 2 / T)) * Φ := w816711
      _ = 4 * w809109 * Φ * M * (k ^ 2 * σ ^ 2 / T) := by ring
  have h2 : 2 * (k * σ) * E ≤ 10 * w809109 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * w223391) := by
    have u1 : (k + 1) * 2 * w277312 ≤ 4 * k * M := by
      have a1 : (k + 1) * 2 * w277312 ≤ (2 * k) * 2 * w277312 :=
        mul_le_mul_of_nonneg_right (by linarith) w914672
      have a2 : 4 * k * w277312 ≤ 4 * k * M := mul_le_mul_of_nonneg_left w234552 (by linarith)
      linarith
    have w780697 : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * w277312) ≤
        M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * w223391) := by
      have v1 : k * σ * ((k + 1) * 2 * w277312) ≤ k * σ * (4 * k * M) := mul_le_mul_of_nonneg_left u1 hA
      have v2 : M * (k ^ 2 * σ) ≤ M * (M * k ^ 2 * w223391) := by
        have w247127 : k ^ 2 * σ ≤ k ^ 2 * w223391 := mul_le_mul_of_nonneg_left w447567 (sq_nonneg k)
        have w187560 : k ^ 2 * w223391 ≤ M * (k ^ 2 * w223391) := le_mul_of_one_le_left (by positivity) hM
        have := le_trans w247127 w187560
        have := mul_le_mul_of_nonneg_left this w646646
        linarith [show M * (M * (k ^ 2 * w223391)) = M * (M * k ^ 2 * w223391) by ring]
      have e : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * w277312) =
          M * (k * hi * σ * ϖ) + M * (k ^ 2 * σ) + k * σ * ((k + 1) * 2 * w277312) := by ring
      have e' : k * σ * (4 * k * M) = 4 * (M * (k ^ 2 * σ)) := by ring
      linarith
    have w991243 : 2 * (k * σ) * E = 2 * w809109 * w030644 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * w277312)) := by
      rw [hE]; ring
    have u4 : 2 * w809109 * w030644 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * w277312)) ≤
        2 * w809109 * w030644 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * w223391)) :=
      mul_le_mul_of_nonneg_left w780697 (by positivity)
    have w801816 : 2 * w809109 * w030644 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * w223391)) ≤
        2 * w809109 * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * w223391)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left w155282 (by positivity)
    have w287050 : 2 * w809109 * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * w223391)) ≤
        10 * w809109 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * w223391) := by
      have : 0 ≤ w809109 * Φ * M * (k * hi * σ * ϖ) := by positivity
      linarith
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * w223391 + k ^ 2 * σ ^ 2 / T := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h3 : w694046 * M * (hi ^ 2 + M * k ^ 2 * w223391 + k ^ 2 * σ ^ 2 / T) ≤ Φ * M * B := by
    have : hi ^ 2 + M * k ^ 2 * w223391 + k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h' : w694046 * M ≤ Φ * M := mul_le_mul_of_nonneg_right w082353 w646646
    calc w694046 * M * (hi ^ 2 + M * k ^ 2 * w223391 + k ^ 2 * σ ^ 2 / T) ≤ w694046 * M * B :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ Φ * M * B := mul_le_mul_of_nonneg_right h' hB0
  have w284278 : 1 ≤ Φ * M := one_le_mul_of_one_le_of_one_le w133111 hM
  have h4 : 3 * (k ^ 2 * σ ^ 2 / T) ≤ 3 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h'' : B ≤ Φ * M * B := le_mul_of_one_le_left hB0 w284278
    linarith
  have h5 : 10 * w809109 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * w223391) ≤ 10 * w809109 * Φ * M * B := by
    have h' : k * hi * σ * ϖ + M * k ^ 2 * w223391 ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have w911673 := mul_le_mul_of_nonneg_right w140745 (mul_nonneg w646646 hB0)
  have w727708 : w166801 * M * B = w166801 * (M * B) := by ring
  rw [w727708]
  have w632523 : 4 * w809109 * Φ * M * (k ^ 2 * σ ^ 2 / T) ≤ 4 * w809109 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  linarith [h1, h2, h2b, h3, h4, h5, w632523, w911673]

set_option maxHeartbeats 800000 in
theorem exact (hS : w416668) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : w131897 → Box N), w369767 Z →
    ∀ D : w904492.v999155 w.A.M k, (∀ u, D.g u = w320320 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, v166931 ℓ D.v565840 v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log w716763 / w716763) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T)) ∧
      ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
        dist (D.v565840.v892529 ((s : ℚ), 1))
            (((k : ℝ≥0) * σ') • (w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) ^ 2 ≤
          Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log w716763 / w716763) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨w591178, hC⟩ := w614479 hS 1
  obtain ⟨w809109, hL⟩ := w055625 hS 1
  obtain ⟨w593578, hP⟩ := w534964 hS 1
  obtain ⟨w151872, hI⟩ := w216678 hS 1
  obtain ⟨cF, hF⟩ := w407366.w347763 hS
  obtain ⟨w752463, hO⟩ := w407366.w308158 hS
  refine ⟨w591178 + w809109 + w593578 + w151872 + cF + w752463 + 100 * (w809109 + w593578 + w151872 + 1) + 10, fun c hc w sc g hR hG Pl w776805 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H w181343
    lo hi hsupp w950397 hlh w716763 w605446 w328243 Θ hm hQ w981415 hH w813904 J k ν hν w809222 w602379 w198784 w941235 σ' hσ1 w733617 w246832 hΛ Z w512847 D w105040 w054985 hDz => ?_⟩
  have w890153 := w415417 (by omega) hR hσ1 w813904 w981415 hΛ
  obtain ⟨w879478, w320978, w597482, w155282, hn, w298823⟩ := w890153
  have w213750 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ w320978 hc') hG
  have w079840 : ∀ c' : ℕ, c' ≤ c → w780015 c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    w409104 hc' w879478 w320978 w597482 w181343
  have w907243 : ∀ c' : ℕ, c' ≤ c → w111917 c' sc g := fun c' hc' => w111917.mono hc' hR
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) w809222)
  have w814958 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le w259957 (by norm_num)
  have w971163 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans w259957 w733617)
  have w094699 : 0 ≤ hi := le_trans w971163.le hlh
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w133111 : (1 : ℝ) ≤ Θ ^ (cF + 2) := one_le_pow₀ (by linarith)
  have w316745 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have w287345 : Θ ^ cF ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have w731313 : ((100 * (w809109 + w593578 + w151872 + 1) : ℕ) : ℝ) * Θ ^ (cF + 2) ≤ Θ ^ c :=
    w124611 (by omega) w155282
  have w234552 : √(Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have w504687 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ^ 2 ≤ w249205 sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC w591178 le_rfl w sc g (w907243 w591178 (by omega)) (w213750 w591178 (by omega)) e st m l L q₀ N Q H
      (w079840 w591178 (by omega)) J u hu).2.1 Z w512847
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  constructor
  · exact hO c (by omega) w sc g hR hG e st m l L q₀ N Q H w181343 lo hi hsupp w950397 hlh w716763 w605446 w328243 Θ hm hQ w981415 hH w813904
      J ν hν w809222 w602379 w198784 w941235 σ' hσ1 w733617 w246832 hΛ Z w512847 D w105040 w054985 hDz
  · intro s hs w109850
    have w800715 := hL w809109 le_rfl w sc g (w907243 w809109 (by omega)) (w213750 w809109 (by omega)) e st m l L q₀ N Q H (w079840 w809109 (by omega))
      lo hi hsupp w950397 hlh w716763 w605446 w328243 Θ hm hQ J ν hν w809222 w602379 w198784 σ' hσ1 w733617 w246832 (w298823 w809109 (by omega)) Z w512847 (2 + (σ' : ℝ) / sc.T ^ 2)
      (by positivity) s hs w109850 D w105040 hDz
    rw [pow_one] at w800715
    have hp : (((s : ℚ), (1 : ℚ)) : ℚ × ℚ) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have w974735 := hF cF le_rfl w sc g (w907243 cF (by omega)) (w213750 cF (by omega)) e st m l L q₀ N Q H
      (w079840 cF (by omega)) lo hi hsupp w950397 hlh Θ hm hQ w981415 w813904 J ν hν w809222 w602379 w198784 (fun u => (w941235 u).1) σ' hσ1 w733617
      w246832 (w298823 cF (by omega)) Z w512847 D w105040 w054985 hDz _ hp
    have hcs := w504687 s hs
    rw [w903466.v758105, w903466.w889675, w903466.w659468]
    push_cast
    have hK : (14 * (w809109 : ℝ) + 4) * Θ ^ (cF + 2) ≤ Θ ^ c := by
      refine le_trans ?_ w731313
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ w593578 := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ w151872 := Nat.cast_nonneg _
      linarith
    refine le_trans (le_of_eq ?_) (w129866 w578897 w259957 (by linarith) (by linarith) hM1 (Real.sqrt_nonneg _) w234552 w814958 w094699 (Real.sqrt_nonneg _)
      (Nat.cast_nonneg w809109) (by positivity) (by positivity) w316745 w287345 w133111 hK w974735 hcs w800715)
    ring

end w920300.v307400
