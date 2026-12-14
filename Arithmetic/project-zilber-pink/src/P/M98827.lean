module
public import Mathlib
public import P.M47972
public import P.M02033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580.w175431

theorem w174226 {N w186996 T T' β ε z Λ M w231127 w183586 w234091 w924499 w744042 w294459 w803620 w174642 w839467 B₁ W b₁ b₂ w208879 w731930 err E E' δ : ℝ}
    (hN : 1 ≤ N) (hn : 1 ≤ w186996) (hT : 100 ≤ T) (hT' : 256 * T ^ 2 ≤ T')
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (w650175 : z ≤ T) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (h0 : 0 ≤ w294459 + w803620 + 2 * B₁ - 2 * b₂ + b₁ + W + (2 * E + E' + 60 * δ) * w731930)
    (w767853 : w294459 ≤ N * w231127 - N * w234091 + N * w186996 * (Λ * (β / T') + 100 * ε * √z * M) + w174642)
    (w109544 : w803620 ≤ N * w183586 - N * w924499 + N * w186996 * (Λ * (β / T') + 100 * ε * √z * M) + w839467)
    (hp : b₁ - 2 * b₂ ≤ N * w744042 + w186996 * N * M * err + 2 * w208879 * Λ)
    (hY : w208879 ≤ 10 * T ^ 4 * (w186996 * N)) (w895881 : w731930 ≤ M * √(w186996 * N * z))
    (hE : E = 2 * (ε + 1 / T') * √(w186996 * N)) (w745764 : E' = (T ^ 3)⁻¹ * √(w186996 * N)) (hδ : δ = T'⁻¹)
    (w032394 : err ≤ 1 / (4 * T)) (w609081 : 20 * T ^ 4 * Λ ≤ β / 2) (hX : w174642 + w839467 + 2 * B₁ + W ≤ N * β / 2) :
    w234091 + w924499 - w744042 ≤ w231127 + w183586 + w186996 * (Λ * (β / T) + 300 * ε * √z * M + M / T) + w186996 * β := by
  have w404670 : 0 < T := by linarith
  have w388132 : 0 < T' := by have : 0 < 256 * T ^ 2 := by positivity
                              linarith
  have ha : 1 ≤ w186996 * N := one_le_mul_of_one_le_of_one_le hn hN
  have ha0 : 0 ≤ w186996 * N := by linarith
  set s := √(w186996 * N) with hs
  have hss : s * s = w186996 * N := Real.mul_self_sqrt ha0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsa : s ≤ w186996 * N := by nlinarith only [hss, hs0, ha]
  have w240261 : √(w186996 * N * z) = s * √z := Real.sqrt_mul ha0 z
  have w333658 : 0 ≤ √z := Real.sqrt_nonneg z
  have w118144 : √z ≤ T := Real.sqrt_le_iff.mpr ⟨w404670.le, by nlinarith only [w650175, hT, hz]⟩
  have w639332 : 0 ≤ 2 * E + E' + 60 * δ := by rw [hE, w745764, hδ]; positivity
  have h1 : (2 * E + E' + 60 * δ) * w731930 ≤ (2 * E + E' + 60 * δ) * (M * √(w186996 * N * z)) :=
    mul_le_mul_of_nonneg_left w895881 w639332
  have w264636 : 60 * (s / T') ≤ 60 * ((w186996 * N) / T') := by
    have := div_le_div_of_nonneg_right hsa w388132.le
    linarith
  have w229801 : 0 ≤ M * √z := mul_nonneg hM w333658
  have h2 : (2 * E + E' + 60 * δ) * (M * √(w186996 * N * z)) ≤
      w186996 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by
    rw [hE, w745764, hδ, w240261]
    have e1 : (2 * (2 * (ε + 1 / T') * s) + (T ^ 3)⁻¹ * s + 60 * T'⁻¹) * (M * (s * √z)) =
        M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (s * s) + 60 * (s / T')) := by ring
    rw [e1, hss]
    calc M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (w186996 * N) + 60 * (s / T'))
        ≤ M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (w186996 * N) + 60 * ((w186996 * N) / T')) :=
          mul_le_mul_of_nonneg_left (by linarith) w229801
      _ = w186996 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by ring
  have w476991 : 2 * w208879 * Λ ≤ w186996 * N * (β / 2) := by
    have h3 : 2 * w208879 * Λ ≤ 2 * (10 * T ^ 4 * (w186996 * N)) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ
    have h4 : 2 * (10 * T ^ 4 * (w186996 * N)) * Λ = w186996 * N * (20 * T ^ 4 * Λ) := by ring
    have h5 : w186996 * N * (20 * T ^ 4 * Λ) ≤ w186996 * N * (β / 2) := mul_le_mul_of_nonneg_left w609081 ha0
    linarith
  have w205049 : N * β / 2 ≤ w186996 * N * (β / 2) := by
    have : N * β / 2 = 1 * N * (β / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by linarith)) (by linarith)
  have hsum : N * (w234091 + w924499 - w744042) ≤ N * (w231127 + w183586) + N * w186996 * (2 * (Λ * (β / T')) +
      M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) + w186996 * N * β := by
    have w601432 : w186996 * N * M * err = N * w186996 * (M * err) := by ring
    have hM2 : w186996 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        N * w186996 * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have w354342 : N * w186996 * (2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) =
        2 * (N * w186996 * (Λ * (β / T') + 100 * ε * √z * M)) + N * w186996 * (M * err) +
          N * w186996 * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hnb : w186996 * N * β = w186996 * N * (β / 2) + w186996 * N * (β / 2) := by ring
    rw [w354342, hnb]
    linarith [h0, w767853, w109544, hp, h1, h2, w476991, hX, w205049, w601432, hM2]
  have w751357 : 2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) ≤
      Λ * (β / T) + 300 * ε * √z * M + M / T := by
    have w414016 : T ≤ T ^ 2 := by nlinarith only [hT]
    have hb1 : β / T' ≤ β / (2 * T) := div_le_div_of_nonneg_left hβ (by positivity) (by linarith)
    have hb2 : 2 * (Λ * (β / T')) ≤ Λ * (β / T) := by
      have : β / (2 * T) = β / T / 2 := by field_simp
      have h' := mul_le_mul_of_nonneg_left hb1 hΛ
      rw [this] at h'
      linarith
    have w094685 : √z * (64 / T') ≤ 1 / (4 * T) := by
      have : 64 / T' ≤ 64 / (256 * T ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT'
      have w008945 : 64 / (256 * T ^ 2) = 1 / (4 * T) / T := by field_simp; ring
      calc √z * (64 / T') ≤ T * (64 / (256 * T ^ 2)) := mul_le_mul w118144 this (by positivity) w404670.le
        _ = 1 / (4 * T) := by rw [w008945]; field_simp
    have w423175 : √z * (T ^ 3)⁻¹ ≤ 1 / (4 * T) := by
      have h3 : √z * (T ^ 3)⁻¹ ≤ T * (T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right w118144 (by positivity)
      have h4 : T * (T ^ 3)⁻¹ = 1 / T / T := by field_simp
      have h5 : 1 / T / T ≤ 1 / (4 * T) := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; nlinarith only [hT]
      linarith
    have hq : err + √z * (64 / T' + (T ^ 3)⁻¹) ≤ 1 / T := by
      have : 1 / T = 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) := by field_simp; ring
      have : 0 < 1 / (4 * T) := by positivity
      linarith
    have hMq : M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hq hM
    have w247811 : 0 ≤ ε * √z * M := by positivity
    have e2 : M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        204 * (ε * √z * M) + M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) := by ring
    have w694113 : M / T = M * (1 / T) := by ring
    rw [e2, w694113]
    linarith
  have w595136 : 0 < N := by linarith
  have hfin : N * (w234091 + w924499 - w744042) ≤ N * (w231127 + w183586 + w186996 * (Λ * (β / T) + 300 * ε * √z * M + M / T) + w186996 * β) := by
    have := mul_le_mul_of_nonneg_left w751357 (by positivity : (0 : ℝ) ≤ N * w186996)
    linarith
  exact le_of_mul_le_mul_left hfin w595136

theorem w746220 {T T' N R β G G₁ w186996 z r : ℝ} {w591178 c : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : 1 ≤ N) (hN2 : N ≤ T' ^ w591178 + 1) (hR : 1 ≤ R) (w797648 : R ^ c ≤ β) (w236722 : T ^ c ≤ β)
    (hc : 200 * (w591178 + 3) * (w591178 + 3) ≤ c) (w736210 : 0 ≤ Real.log (β * G)) (hG : Real.log (β * G) ≤ 2 * T')
    (w096988 : 0 ≤ Real.log (β * G₁)) (hG₁ : Real.log (β * G₁) ≤ 2 * T') (w143865 : 0 ≤ w186996) (hn : w186996 ≤ T)
    (w333658 : 0 ≤ z) (w650175 : z ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ 2 * T ^ 3) :
    (N * R * T' * Real.log (β * G₁)) ^ w591178 + (N * R * T' * Real.log (β * G)) ^ w591178 +
        2 * (r * (2000 * (√(w186996 * N * z) + 2))) +
        10 ^ 6 * (N * R * T') ^ (w591178 + 2) * Real.log (100 * (N * R * T') ^ (w591178 + 2) / T'⁻¹) ≤ N * β / 2 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w798747 : T ^ 5 ≤ T' := by rw [hT']; exact pow_le_pow_right₀ w857782 (by norm_num)
  have w933929 : T ≤ T' := by rw [hT']; exact le_self_pow₀ w857782 (by norm_num)
  have w783926 : (1 : ℝ) ≤ T' := by linarith
  set Q := N * R * T' with hQ
  have w751008 : 1 ≤ N * R := one_le_mul_of_one_le_of_one_le hN1 hR
  have w754011 : T' ≤ Q := by rw [hQ]; nlinarith only [w751008, w783926]
  have w068227 : N ≤ Q := by
    rw [hQ]
    have : N ≤ N * R := le_mul_of_one_le_right (by linarith) hR
    nlinarith only [this, w783926, w751008]
  have w146387 : 1 ≤ Q := by linarith
  have w307765 : 0 ≤ Q := by linarith
  set m := 3 * w591178 + 5 with hm
  have w462571 : ∀ k : ℕ, k ≤ m → Q ^ k ≤ Q ^ m := fun k hk => pow_le_pow_right₀ w146387 hk
  have hX : ∀ G' : ℝ, 0 ≤ Real.log (β * G') → Real.log (β * G') ≤ 2 * T' →
      (N * R * T' * Real.log (β * G')) ^ w591178 ≤ Q ^ m := by
    intro G' h0 h1
    have hb : N * R * T' * Real.log (β * G') ≤ Q ^ 3 := by
      have h2 : 2 * T' ≤ Q ^ 2 := by
        calc 2 * T' ≤ T' * T' := by nlinarith only [w933929, hT]
          _ ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul w754011 w754011 (by linarith) w307765
      calc N * R * T' * Real.log (β * G') ≤ Q * (2 * T') := mul_le_mul_of_nonneg_left h1 w307765
        _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left h2 w307765
        _ = Q ^ 3 := by ring
    calc (N * R * T' * Real.log (β * G')) ^ w591178 ≤ (Q ^ 3) ^ w591178 := pow_le_pow_left₀ (by positivity) hb w591178
      _ = Q ^ (3 * w591178) := by rw [← pow_mul]
      _ ≤ Q ^ m := w462571 _ (by omega)
  have w493827 := hX G₁ w096988 hG₁
  have hXB := hX G w736210 hG
  have hB : 2 * (r * (2000 * (√(w186996 * N * z) + 2))) ≤ 32000 * Q ^ m := by
    have hx0 : 0 ≤ w186996 * N * z := by positivity
    have hsq : √(w186996 * N * z) ≤ w186996 * N * z + 1 := by
      rw [Real.sqrt_le_left] <;> nlinarith [hx0]
    have hnz : w186996 * z ≤ T ^ 2 := by nlinarith
    have h1 : w186996 * N * z ≤ T ^ 2 * N := by nlinarith
    have h2 : √(w186996 * N * z) + 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have h3 : 2 * (r * (2000 * (√(w186996 * N * z) + 2))) ≤ 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) := by
      have : 0 ≤ √(w186996 * N * z) + 2 := by positivity
      gcongr
    have h4 : 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) = 32000 * (T ^ 5 * N) := by ring
    have h5 : T ^ 5 * N ≤ Q * Q := mul_le_mul (w798747.trans w754011) w068227 (by linarith) w307765
    have w911673 : Q * Q ≤ Q ^ m := by rw [← sq]; exact w462571 2 (by omega)
    linarith
  have hW : 10 ^ 6 * Q ^ (w591178 + 2) * Real.log (100 * Q ^ (w591178 + 2) / T'⁻¹) ≤ 10 ^ 8 * Q ^ m := by
    have hl : Real.log (100 * Q ^ (w591178 + 2) / T'⁻¹) ≤ 100 * Q ^ (w591178 + 3) := by
      rw [div_inv_eq_mul]
      have hpos : 0 ≤ 100 * Q ^ (w591178 + 2) * T' := by positivity
      calc Real.log (100 * Q ^ (w591178 + 2) * T') ≤ 100 * Q ^ (w591178 + 2) * T' := Real.log_le_self hpos
        _ ≤ 100 * Q ^ (w591178 + 2) * Q := mul_le_mul_of_nonneg_left w754011 (by positivity)
        _ = 100 * Q ^ (w591178 + 3) := by ring
    calc 10 ^ 6 * Q ^ (w591178 + 2) * Real.log (100 * Q ^ (w591178 + 2) / T'⁻¹)
        ≤ 10 ^ 6 * Q ^ (w591178 + 2) * (100 * Q ^ (w591178 + 3)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 10 ^ 8 * Q ^ (2 * w591178 + 5) := by ring
      _ ≤ 10 ^ 8 * Q ^ m := mul_le_mul_of_nonneg_left (w462571 _ (by omega)) (by norm_num)
  have hQb : Q ≤ 2 * R * T ^ (20 * w591178 + 20) := by
    have h1 : Q ≤ (T' ^ w591178 + 1) * R * T' := by
      rw [hQ]; gcongr
    have h2 : (T' ^ w591178 + 1) * R * T' ≤ 2 * R * T' ^ (w591178 + 1) := by
      have : 1 ≤ T' ^ w591178 := one_le_pow₀ w783926
      have e : 2 * R * T' ^ (w591178 + 1) = (T' ^ w591178 + T' ^ w591178) * R * T' := by ring
      rw [e]; gcongr
    have e2 : T' ^ (w591178 + 1) = T ^ (20 * w591178 + 20) := by rw [hT', ← pow_mul]; ring_nf
    linarith [e2 ▸ h2]
  set a := 5 + m + (20 * w591178 + 20) * m with ha
  have w544475 : 2 * 10 ^ 9 * Q ^ m ≤ T ^ a * R ^ m := by
    have h1 : Q ^ m ≤ (2 * R * T ^ (20 * w591178 + 20)) ^ m := pow_le_pow_left₀ w307765 hQb m
    have h2 : (2 * R * T ^ (20 * w591178 + 20)) ^ m = 2 ^ m * R ^ m * T ^ ((20 * w591178 + 20) * m) := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have h3 : (2 : ℝ) ^ m ≤ T ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have h4 : (2 * 10 ^ 9 : ℝ) ≤ T ^ 5 := by
      calc (2 * 10 ^ 9 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
    have e : T ^ a = T ^ 5 * T ^ m * T ^ ((20 * w591178 + 20) * m) := by rw [ha, pow_add, pow_add]
    rw [e]
    calc 2 * 10 ^ 9 * Q ^ m ≤ 2 * 10 ^ 9 * (2 ^ m * R ^ m * T ^ ((20 * w591178 + 20) * m)) := by
          rw [← h2]; gcongr
      _ ≤ T ^ 5 * (T ^ m * R ^ m * T ^ ((20 * w591178 + 20) * m)) := by gcongr
      _ = T ^ 5 * T ^ m * T ^ ((20 * w591178 + 20) * m) * R ^ m := by ring
  have hab : 2 * a ≤ c ∧ 2 * m ≤ c := by
    constructor <;> nlinarith [hc]
  have w117257 : (T ^ a * R ^ m) ^ 2 ≤ β ^ 2 := by
    have h1 : (T ^ a * R ^ m) ^ 2 = T ^ (2 * a) * R ^ (2 * m) := by ring
    rw [h1, sq β]
    exact mul_le_mul ((pow_le_pow_right₀ w857782 hab.1).trans w236722) ((pow_le_pow_right₀ hR hab.2).trans w797648)
      (by positivity) (le_trans (by positivity) w236722)
  have w814361 : 0 ≤ β := le_trans (by positivity) w236722
  have w287828 : T ^ a * R ^ m ≤ β := (pow_le_pow_iff_left₀ (by positivity) w814361 two_ne_zero).mp w117257
  have w780358 : 0 ≤ Q ^ m := by positivity
  have w205049 : β ≤ N * β := le_mul_of_one_le_left w814361 hN1
  linarith

theorem w552561 {σ : Type} [Fintype σ] [Nonempty σ] {Ps : Finset Nat.Primes} {N w591178 c : ℕ}
    {w129223 w889255 s : σ → Nat.Primes → ℝ} {w282358 : Nat.Primes → ℝ}
    {T T' β ε z R w231127 w183586 r b₁ b₂ w731930 w208879 : ℝ} {sc' w080718 : w816080}
    (hT : 100 ≤ T) (hT' : T' = T ^ 20) (w690640 : T' ^ w591178 ≤ N) (hN2 : (N : ℝ) ≤ T' ^ w591178 + 1) (hR : 1 ≤ R)
    (w797648 : R ^ c ≤ β) (w236722 : T ^ c ≤ β) (hc : 200 * (w591178 + 3) * (w591178 + 3) ≤ c)
    (w195375 : 1 ≤ β) (w331395 : Real.log β ≤ T) (w553095 : sc'.T = T') (w549095 : w080718.T = T')
    (w940100 : (Fintype.card σ : ℝ) ≤ T) (w333658 : 0 ≤ z) (w650175 : z ≤ T) (hε : 0 ≤ ε) (hr1 : 1 ≤ r)
    (hr : r ≤ 2 * T ^ 3) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) (w273951 : ∀ P, 0 ≤ w282358 P)
    (h0 : 0 ≤ N * (w231127 - ∑ P ∈ Ps, Real.log P * ∑ α, (w129223 α P - β / T' - 100 * ε * w282358 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * w080718.G)) ^ w591178 +
      (N * (w183586 - ∑ P ∈ Ps, Real.log P * ∑ α, (w889255 α P - β / T' - 100 * ε * w282358 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ w591178) +
      2 * (r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2))) - 2 * b₂ + b₁ +
      10 ^ 6 * (N * R * T') ^ (w591178 + 2) * Real.log (100 * (N * R * T') ^ (w591178 + 2) / T'⁻¹) +
      (2 * (2 * (ε + 1 / T') * Real.sqrt (Fintype.card σ * N)) +
        (T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) + 60 * T'⁻¹) * w731930)
    (hp : b₁ - 2 * b₂ ≤ ∑ P ∈ Ps, Real.log P *
      (∑ w219224 : σ × Fin N, s w219224.1 P * Real.log P + w282358 P * (Fintype.card (σ × Fin N) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * w208879))
    (hY : w208879 ≤ 10 * T ^ 4 * (Fintype.card σ * N))
    (w032394 : 3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T))
    (w099661 : ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2)
    (w895881 : w731930 ≤ ∑ P ∈ Ps, Real.log P * (w282358 P * Real.sqrt (Fintype.card (σ × Fin N) * z))) :
    ∑ P ∈ Ps, Real.log P * ∑ α, (w129223 α P + w889255 α P - s α P * Real.log P) ≤
      w231127 + w183586 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
        (β / T + 300 * ε * w282358 P * Real.sqrt z + w282358 P / T) + Fintype.card σ * β := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w783926 : (1 : ℝ) ≤ T' := by rw [hT']; exact one_le_pow₀ w857782
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ w783926) w690640
  have hn : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have w947763 : 256 * T ^ 2 ≤ T' := by
    rw [hT']
    have w643135 : (256 : ℝ) ≤ T ^ 18 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 18)
    have e : T ^ 20 = T ^ 18 * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right w643135 (by positivity)
  have hβ : 0 ≤ β := le_trans (by positivity) w236722
  have w823810 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hΛ : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => w823810 P
  have hM : 0 ≤ ∑ P ∈ Ps, Real.log P * w282358 P := Finset.sum_nonneg fun P _ => mul_nonneg (w823810 P) (w273951 P)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w959942 : ∀ g' : σ → Nat.Primes → ℝ, ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * w282358 P * Real.sqrt z) =
      ∑ P ∈ Ps, Real.log P * ∑ α, g' α P - Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * w282358 P) := by
    intro g'
    calc ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * w282358 P * Real.sqrt z)
        = ∑ P ∈ Ps, (Real.log P * ∑ α, g' α P - Fintype.card σ * (Real.log P * (β / T') +
            100 * ε * Real.sqrt z * (Real.log P * w282358 P))) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  have w767853 : (N : ℝ) * (w231127 - ∑ P ∈ Ps, Real.log P * ∑ α, (w129223 α P - β / T' - 100 * ε * w282358 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * w080718.G)) ^ w591178 ≤
      N * w231127 - N * ∑ P ∈ Ps, Real.log P * ∑ α, w129223 α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * w282358 P) + (N * R * T' * Real.log (β * w080718.G)) ^ w591178 := by
    rw [w959942 w129223]; ring_nf; exact le_rfl
  have w109544 : (N : ℝ) * (w183586 - ∑ P ∈ Ps, Real.log P * ∑ α, (w889255 α P - β / T' - 100 * ε * w282358 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ w591178 ≤
      N * w183586 - N * ∑ P ∈ Ps, Real.log P * ∑ α, w889255 α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * w282358 P) + (N * R * T' * Real.log (β * sc'.G)) ^ w591178 := by
    rw [w959942 w889255]; ring_nf; exact le_rfl
  have hp' : b₁ - 2 * b₂ ≤ N * ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P +
      Fintype.card σ * N * (∑ P ∈ Ps, Real.log P * w282358 P) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T))) + 2 * w208879 * ∑ P ∈ Ps, Real.log P := by
    refine le_trans hp (le_of_eq ?_)
    have w058584 : ∀ P : Nat.Primes, ∑ w219224 : σ × Fin N, s w219224.1 P * Real.log P =
        N * ∑ α, s α P * Real.log P := by
      intro P
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ P ∈ Ps, Real.log P * (∑ w219224 : σ × Fin N, s w219224.1 P * Real.log P + w282358 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * w208879)
        = ∑ P ∈ Ps, ((N : ℝ) * (Real.log P * ∑ α, s α P * Real.log P) +
            Fintype.card σ * N * (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) +
              10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) * ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T))) *
              (Real.log P * w282358 P) + 2 * w208879 * Real.log P) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [w058584 P, hcard]
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
  have w160419 : w731930 ≤ (∑ P ∈ Ps, Real.log P * w282358 P) * Real.sqrt (Fintype.card σ * N * z) := by
    refine le_trans w895881 (le_of_eq ?_)
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have w609081 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ β / 2 := by
    have h1 := w099661
    have w704080 : 7 ≤ c := le_trans (by nlinarith only [Nat.zero_le w591178]) hc
    have h7 : T ^ 7 ≤ β := le_trans (pow_le_pow_right₀ w857782 w704080) w236722
    have h2 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ 20 * T ^ 4 * (2 * T ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 40 * T ^ 6 ≤ T ^ 7 / 2 := by
      have e : T ^ 7 = T * T ^ 6 := by ring
      have w911673 : 0 < T ^ 6 := by positivity
      rw [e]; nlinarith only [w911673, hT]
    linarith
  have w075897 : ∀ w454187 : w816080, w454187.T = T' → 0 ≤ Real.log (β * w454187.G) ∧ Real.log (β * w454187.G) ≤ 2 * T' := by
    intro w454187 hs
    have w417284 : 1 ≤ w454187.G := by linarith [w454187.w487912, w454187.w935568]
    refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le w195375 w417284), ?_⟩
    rw [Real.log_mul (by linarith) (by linarith)]
    have he1 : w454187.e ≤ 1 := le_trans w454187.w174030 (by rw [div_le_one (by linarith [w454187.w487912])]; linarith [w454187.w487912])
    have w415612 : Real.log w454187.G ≤ Real.log (w454187.G / w454187.e) :=
      Real.log_le_log (by linarith) (le_div_self (by linarith) w454187.w126749 he1)
    have hTT' : T ≤ T' := by rw [hT']; exact le_self_pow₀ w857782 (by norm_num)
    linarith [w454187.w815338]
  have hX := w746220 (N := (N : ℝ)) (w186996 := (Fintype.card σ : ℝ)) hT hT' hN hN2 hR w797648 w236722 hc (w075897 sc' w553095).1
    (w075897 sc' w553095).2 (w075897 w080718 w549095).1 (w075897 w080718 w549095).2 (by positivity) w940100 w333658 w650175 (by linarith) hr
  have hfin := w174226 hN hn hT w947763 hε w333658 w650175 hΛ hM hβ h0 w767853 w109544 hp' hY w160419 rfl rfl rfl
    w032394 w609081 hX
  have eL : ∑ P ∈ Ps, Real.log P * ∑ α, (w129223 α P + w889255 α P - s α P * Real.log P) =
      ∑ P ∈ Ps, Real.log P * ∑ α, w129223 α P + ∑ P ∈ Ps, Real.log P * ∑ α, w889255 α P -
        ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have w316332 : ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * w282358 P * Real.sqrt z + w282358 P / T) =
      (∑ P ∈ Ps, Real.log P) * (β / T) + 300 * ε * Real.sqrt z * (∑ P ∈ Ps, Real.log P * w282358 P) +
        (∑ P ∈ Ps, Real.log P * w282358 P) / T := by
    calc ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * w282358 P * Real.sqrt z + w282358 P / T)
        = ∑ P ∈ Ps, (Real.log P * (β / T) + 300 * ε * Real.sqrt z * (Real.log P * w282358 P) +
            Real.log P * w282358 P / T) := Finset.sum_congr rfl fun P _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_div]
  rw [eL, w316332]
  exact hfin

end w883580.w175431
