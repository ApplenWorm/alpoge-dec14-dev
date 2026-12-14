module

public import P.M05019
public import P.M48366
public import P.M80471
public import P.M92064
public import P.M71475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w841240

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w572888 {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (h : w518834 K Q) :
    w518834 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  have : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by positivity
  exact mul_le_mul_of_nonneg_left hK this

private theorem v351515 {G m σ : ℝ} (hG : 10 ^ 4 ≤ G) (w763151 : m ≤ G) (hσ : 1 ≤ σ)
    (w174783 : σ ≤ 3 * G ^ 3) :
    G ^ 10 + 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) + 2 * (1 / (8 * (2 * G ^ 10)))
      ≤ 2 * G ^ 10 := by
  have w736210 : 0 < G := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w833019 : 0 < G ^ 10 := by positivity
  have hx : σ / (1 / (2 * G ^ 10)) = σ * (2 * G ^ 10) := by field_simp
  have hx0 : 0 < σ * (2 * G ^ 10) := by positivity
  have w984379 : σ * (2 * G ^ 10) ≤ G ^ 14 := by
    have h1 : σ * (2 * G ^ 10) ≤ 3 * G ^ 3 * (2 * G ^ 10) := mul_le_mul_of_nonneg_right w174783 (by positivity)
    have h2 : 3 * G ^ 3 * (2 * G ^ 10) = 6 * G ^ 13 := by ring
    have h3 : 6 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : G * G ^ 13 = G ^ 14 := by ring
    linarith
  have w463900 : Real.log (σ / (1 / (2 * G ^ 10))) ≤ 14 * G := by
    rw [hx]
    calc Real.log (σ * (2 * G ^ 10)) ≤ Real.log (G ^ 14) := Real.log_le_log hx0 w984379
      _ = 14 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 14 * G := by linarith [Real.log_le_sub_one_of_pos w736210]
  have w823810 : 0 ≤ Real.log (σ / (1 / (2 * G ^ 10))) := by
    rw [hx]; apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hσ (by have := one_le_pow₀ (n := 10) w417284; linarith)
  have hA : 20 * (5 * m) * σ ≤ 300 * G ^ 4 := by
    have : m * σ ≤ G * (3 * G ^ 3) := mul_le_mul w763151 w174783 (by linarith) w736210.le
    nlinarith
  have hB : 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) ≤ 300 * G ^ 4 * (15 * G) := by
    apply mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have w534712 : (10 : ℝ) ^ 20 ≤ G ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hG 5
    norm_num at this ⊢; linarith
  have hC : 300 * G ^ 4 * (15 * G) ≤ G ^ 10 / 2 := by
    have e1 : 300 * G ^ 4 * (15 * G) = 4500 * G ^ 5 := by ring
    have e2 : G ^ 10 = G ^ 5 * G ^ 5 := by ring
    rw [e1, e2]; nlinarith
  have hD : 2 * (1 / (8 * (2 * G ^ 10))) ≤ G ^ 10 / 2 := by
    have : 2 * (1 / (8 * (2 * G ^ 10))) ≤ 1 := by
      rw [div_eq_mul_inv]; have : (8 * (2 * G ^ 10))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  linarith

private theorem v050269 {G : ℝ} (hG : 10 ^ 4 ≤ G) :
    G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8) ≤ G ^ 64 := by
  have w736210 : 0 < G := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have h2 : 2 * G ^ 10 ≤ G ^ 11 := by
    have : 2 * G ^ 10 ≤ G * G ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : G * G ^ 10 = G ^ 11 := by ring
    linarith
  have w463900 : Real.log ((2 * G ^ 10) ^ 8) ≤ 88 * G := by
    rw [Real.log_pow]
    have : Real.log (2 * G ^ 10) ≤ Real.log (G ^ 11) := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    have hl := Real.log_le_sub_one_of_pos w736210
    push_cast at this ⊢
    nlinarith
  have hp : (2 * G ^ 10) ^ 6 = 64 * G ^ 60 := by ring
  have hp0 : 0 ≤ (2 * G ^ 10) ^ 6 := by positivity
  have w626430 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  calc G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8)
      ≤ G ^ 10 + 64 * G ^ 60 * (88 * G) := by rw [hp] at hp0 ⊢; nlinarith
    _ ≤ G ^ 64 := by
      have e1 : G ^ 64 = G ^ 61 * G ^ 3 := by ring
      have e2 : G ^ 10 ≤ G ^ 61 := pow_le_pow_right₀ w417284 (by norm_num)
      have w694113 : 0 ≤ G ^ 61 := by positivity
      have w033666 : 64 * G ^ 60 * (88 * G) = 5632 * G ^ 61 := by ring
      rw [e1, w033666]; nlinarith

private theorem w266498 {T G m : ℝ} (hT : 10 ^ 8 ≤ T) (w743664 : T ≤ G) (w459353 : m ≤ T) :
    100 / T + 5 * m * (1 / (2 * G ^ 10)) + 3 * (1 / (8 * (2 * G ^ 10))) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have w404670 : 0 < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w833019 : T ^ 3 ≤ G ^ 10 := by
    have h1 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ w404670.le w743664 3
    have h2 : G ^ 3 ≤ G ^ 10 := pow_le_pow_right₀ w417284 (by norm_num)
    linarith
  have w828013 : 5 * T ^ 2 ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w185557 : m * T ≤ T ^ 2 := by
    have e : T ^ 2 = T * T := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right w459353 w404670.le
  have a1 : 5 * m * (1 / (2 * G ^ 10)) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) w404670]
    nlinarith
  have a2 : 3 * (1 / (8 * (2 * G ^ 10))) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) w404670]
    nlinarith
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg w404670.le, ← Real.sqrt_eq_rpow]
  set t := Real.sqrt T with w709570
  have w654578 : t * t = T := Real.mul_self_sqrt w404670.le
  have w846707 : 0 < t := Real.sqrt_pos.mpr w404670
  have ht : 102 ≤ t := by nlinarith
  have h3 : 100 / T + 1 / T + 1 / T ≤ t⁻¹ := by
    have e : 100 / T + 1 / T + 1 / T = 102 / T := by ring
    rw [e, ← w654578, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem w831927 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R' : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R' →
      (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (K : ∀ i, w.w514595 sc (Q i) a) (B : w131897 → w231710 (κ := κ) Q), w369767 B →
      w.v090508 ((w453656 (κ := κ) ϖ R' K).Y B) (sc.G ^ 64) (sc.G ^ 64) (w648824.v670591 sc 4) := by
  obtain ⟨c₀, hc₀⟩ := w920300.Filter.w658928.w715412
  refine ⟨c₀ + 13000, ?_⟩
  intro w sc g w556666 Θ hΘ w671688 κ m hm w394628 w263410 ϖ R' w070453 w263270 w235926 w751564 Q _ hQ w757490 a K B hB
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w347364 : Θ ^ c₀ ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w671688
  have w795835 : (10 : ℝ) ^ 8 ≤ sc.T := by
    have h1 : Θ ^ 4 ≤ Θ ^ (c₀ + 13000) := pow_le_pow_right₀ w650868 (by omega)
    have h2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    norm_num at h2 ⊢; linarith
  have w394784 : (10 : ℝ) ^ 4 ≤ sc.G := by linarith
  have w736210 : 0 < sc.G := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w329030 : Θ ≤ sc.T := by
    have : Θ ≤ Θ ^ (c₀ + 13000) := le_self_pow₀ w650868 (by omega)
    linarith
  have w340963 : w579524 c₀ sc g := w556666.mono (by omega)
  have w430553 : w518834 ((g.β * sc.T) ^ c₀) Q :=
    w572888 (pow_le_pow_right₀ w556666.w430472 (by omega)) hQ
  obtain ⟨hA, -⟩ := hc₀ w sc g w340963 Θ hΘ w347364 κ m hm w394628 w263410 ϖ R' w070453 w263270 w235926 w751564 Q w430553 w757490 a K B hB
  set G := sc.G with w281082
  set S₁ : ℝ := 2 * G ^ 10 with hS₁
  set σ : ℝ := 1 + (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) with w978826
  have w262360 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have w420806 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    simpa using this
  have hσ1 : 1 ≤ σ := by have : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) := by positivity
                         linarith
  have w174783 : σ ≤ 3 * G ^ 3 := by
    have hk : (κ : ℝ) ≤ sc.T := w263410.trans w329030
    have hm1 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T * (2 * sc.T) * sc.T := by
      apply mul_le_mul (mul_le_mul hk hm1 (by positivity) w404670.le) w420806 w262360 (by positivity)
    have h2 : sc.T * (2 * sc.T) * sc.T ≤ 2 * G ^ 3 := by
      have : sc.T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ w404670.le w743664 3
      nlinarith
    have h3 : (1 : ℝ) ≤ G ^ 3 := one_le_pow₀ w417284
    linarith
  have hcard : Real.log (Fintype.card (w231710 (κ := κ) Q)) ≤ σ ^ 2 := by
    have h1 : (Fintype.card (w231710 (κ := κ) Q) : ℝ) = ∏ α : w536022 κ m, (Q α.2 : ℝ) := by
      simp [w231710, Fintype.card_pi, ZMod.card]
    rw [h1, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    have h2 : ∑ α : w536022 κ m, Real.log (Q α.2) ≤ ∑ _α : w536022 κ m, sc.T ^ (1 / 1000 : ℝ) :=
      Finset.sum_le_sum fun α _ => (w757490 α.2).trans (by linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith
  have hS0 : 0 < S₁ := by positivity
  have w633919 : G ≤ G ^ 3 := le_self_pow₀ w417284 (by norm_num)
  have w626430 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) w394784 3
    norm_num at this ⊢; linarith
  have w178294 : 4 * G ^ 3 ≤ G ^ 10 := by
    have e : G ^ 10 = G ^ 7 * G ^ 3 := by ring
    have h7 : G ≤ G ^ 7 := le_self_pow₀ w417284 (by norm_num)
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w496678 : 8 * G ^ 3 ≤ S₁ := by rw [hS₁]; linarith
  have hr : v477383.w182047.w111917 (S₁ ^ 8) S₁ (1 / S₁) := by
    refine ⟨?_, le_rfl, ?_, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · have h1 : S₁ ^ 8 ≤ G ^ 81 := by
        have e : G ^ 81 = G * (G ^ 10) ^ 8 := by ring
        have e2 : S₁ ^ 8 = 2 ^ 8 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
        rw [e, e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (S₁ ^ 8) ^ 140 ≤ (G ^ 81) ^ 140 := pow_le_pow_left₀ (by positivity) h1 140
      have h3 : (G ^ 81) ^ 140 ≤ G ^ (c₀ + 13000) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ w417284 (by omega)
      exact h2.trans (h3.trans w556666.w659948)
  have hθ : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ S₁ := by
    push_cast
    have : (m : ℝ) ≤ G := w394628.trans (w329030.trans w743664)
    linarith
  have w763151 : (m : ℝ) ≤ G := w394628.trans (w329030.trans w743664)
  have hR := v351515 w394784 w763151 hσ1 w174783
  have key := v477383.w182047.w081097 hr (η := 1 / (8 * S₁)) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) hB
    ((w966174 ϖ R' fun v => w117314 (κ := κ) K v).fix B hB) (5 * (m : ℝ≥0)) hθ hσ1 (by linarith) hcard hA
    (by push_cast; linarith)
    (by have : G ^ 10 ≤ S₁ ^ 8 / 4 := by
          have e : S₁ ^ 8 / 4 = 64 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
          rw [e]; nlinarith [one_le_pow₀ (n := 10) w417284, one_le_pow₀ (n := 7) (one_le_pow₀ (n := 10) w417284),
            (by ring : (G ^ 10) ^ 8 = G ^ 10 * (G ^ 10) ^ 7)]
        exact this)
  refine w178017.v090508.mono w key ?_ ?_ ?_
  · push_cast
    have : S₁ ≤ G ^ 64 := by
      have e : G ^ 64 = G ^ 54 * G ^ 10 := by ring
      have w666177 : G ≤ G ^ 54 := le_self_pow₀ w417284 (by norm_num)
      rw [hS₁, e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · exact v050269 w394784
  · push_cast
    exact w266498 w795835 w743664 (w394628.trans w329030)

end w920300.Filter.w841240
