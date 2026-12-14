module
public import P.M04994

@[expose] public section

noncomputable section
namespace w387988.w898504.w182476
open Finset Real w291805

def w021675 (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

def w804705 (ε θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ 1 / 16 ∧ 3 * w754288 (2 * θ) ≤ ε / 1024 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ) ∧ θ / τ + 2 * θ ≤ 1 / 2 ∧
    2 * w754288 (θ / τ + 2 * θ) ≤ ε / 256

private theorem w722482 {a s q : ℝ} (ha : 0 ≤ a) (w994966 : a ≤ s) (hq : 0 < q) :
    a * Real.log s + a * Real.log q - a * Real.log a ≤ q * s - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [zero_mul, add_zero, sub_zero, sub_self]
    exact mul_nonneg hq.le w994966
  · have hs : 0 < s := lt_of_lt_of_le h w994966
    have key : Real.log (q * s / a) ≤ q * s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_mul hq.ne' hs.ne'] at key
    have h2 := mul_le_mul_of_nonneg_left key ha
    have e : a * (q * s / a - 1) = q * s - a := by field_simp
    rw [e] at h2
    nlinarith [h2]

private theorem w327136 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha

private theorem w314960 {q : ℝ} (w190203 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.log (1 / (1 - q)) ≤ 2 * q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
  have h3 : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
  have h4 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1]; nlinarith
  linarith

theorem w578406 {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w190203 : 0 < q) (w094685 : q < 1) :
    w021675 a b ≤ a * Real.log (1 / q) + b * Real.log (1 / (1 - q)) := by
  have h1 := w722482 ha (le_add_of_nonneg_right hb) w190203
  have h2 := w722482 hb (le_add_of_nonneg_left ha) (sub_pos.mpr w094685)
  unfold w021675
  simp only [Real.negMulLog, one_div, Real.log_inv]
  nlinarith [h1, h2]

theorem w295586 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ w021675 a b := by
  have h1 := w327136 ha hb
  have h2 := w327136 hb ha
  rw [add_comm b a] at h2
  unfold w021675
  simp only [Real.negMulLog]
  nlinarith [h1, h2]

private theorem w564087 {θ p m : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (C D : ℤ → ℝ)
    (w819175 : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (w866059 : ∀ k ∈ s, D k ≤ m) (w965683 : 0 < θ)
    (hθ : θ ≤ 1 / 16) (hp : 0 < p) (w527694 : p ≤ m) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p) :
    ∑ k ∈ s, w021675 (C k) (D k) ≤ 2 * n * (w754288 (2 * θ) * (m * w754288 (p / m))) := by
  have hm : 0 < m := lt_of_lt_of_le hp w527694
  set q := 2 * θ * p / m with hq
  have w190203 : 0 < q := by positivity
  have w094685 : q ≤ 2 * θ := by rw [hq, div_le_iff₀ hm]; nlinarith
  have w142431 : Real.log (1 / (1 - q)) ≤ 2 * q := w314960 w190203.le (by linarith)
  have hL : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ w190203]; linarith)
  have step : ∀ k ∈ s, w021675 (C k) (D k) ≤ C k * Real.log (1 / q) + m * (2 * q) := by
    intro k hk
    have h1 := w578406 (w819175 k hk) (hD0 k hk) w190203 (by linarith)
    have h2 : D k * Real.log (1 / (1 - q)) ≤ m * (2 * q) :=
      (mul_le_mul_of_nonneg_left w142431 (hD0 k hk)).trans
        (mul_le_mul_of_nonneg_right (w866059 k hk) (by positivity))
    linarith
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsum : ∑ k ∈ s, w021675 (C k) (D k) ≤ (2 * n * θ * p) * Real.log (1 / q) + n * (m * (2 * q)) := by
    calc ∑ k ∈ s, w021675 (C k) (D k) ≤ ∑ k ∈ s, (C k * Real.log (1 / q) + m * (2 * q)) := sum_le_sum step
      _ = (∑ k ∈ s, C k) * Real.log (1 / q) + n * (m * (2 * q)) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have w125084 : m * (2 * q) = 4 * θ * p := by rw [hq]; field_simp; ring
  have w502370 : Real.log (1 / q) = -Real.log (2 * θ) + (Real.log m - Real.log p) := by
    rw [one_div, Real.log_inv, hq, Real.log_div (by positivity) hm.ne', Real.log_mul (by positivity) hp.ne']
    ring
  have hφ1 : w754288 (2 * θ) = 2 * θ * (1 + -Real.log (2 * θ)) := by unfold w754288; ring
  have hφ2 : m * w754288 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold w754288
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have w831488 : 0 ≤ -Real.log (2 * θ) := by
    have : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp w527694
    linarith
  rw [hφ1, hφ2]
  rw [w125084, w502370] at hsum
  set L1 := -Real.log (2 * θ)
  set L2 := Real.log m - Real.log p
  have hA : 0 ≤ (n : ℝ) * θ * p * (L1 + L2) := by positivity
  have hB : 0 ≤ (n : ℝ) * θ * p * (L1 * L2) := by positivity
  nlinarith [hA, hB]

private theorem w843184 {ε θ τ p m w : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (A B : ℤ → ℝ)
    (w671926 : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k) (w626069 : ∀ k ∈ s, A k ≤ p) (hε : 0 < ε) (w316566 : ε ≤ 1)
    (w965683 : 0 < θ) (hθ : θ ≤ 1 / 16) (w551961 : 0 < τ) (w463900 : Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ))
    (hξ : θ / τ + 2 * θ ≤ 1 / 2) (w564164 : 2 * w754288 (θ / τ + 2 * θ) ≤ ε / 256) (hp : 0 < p)
    (w527694 : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, w021675 (A k) (B k) ≤ ε / 256 * n * (m * w754288 (p / m) + 2 * (m * w)) := by
  have hm : 0 < m := lt_of_lt_of_le hp w527694
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hφ2 : m * w754288 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold w754288
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp w527694
    linarith
  have w959942 : ∀ c : ℝ, 0 ≤ c → ∑ k ∈ s, A k * c ≤ n * p * c := by
    intro c hc
    calc ∑ k ∈ s, A k * c ≤ ∑ k ∈ s, p * c := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (w626069 k hk) hc
      _ = n * p * c := by rw [sum_const, hs, nsmul_eq_mul]; ring
  rw [hφ2]
  rcases le_or_gt p (τ * m) with w740289 | w657095
  ·
    set o := ε / 256 with ho
    have w116903 : 0 < o := by positivity
    have w122121 : o ≤ 1 / 2 := by rw [ho]; linarith
    have hinv : 1 / o = 256 / ε := by rw [ho]; field_simp
    have hlo : Real.log (1 / (1 - o)) ≤ 2 * o := w314960 w116903.le w122121
    have w308160 : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have step : ∀ k ∈ s, w021675 (A k) (B k) ≤ A k * Real.log (256 / ε) + B k * (2 * o) := by
      intro k hk
      have h1 := w578406 (w671926 k hk) (hB0 k hk) w116903 (by linarith)
      rw [hinv] at h1
      have h2 := mul_le_mul_of_nonneg_left hlo (hB0 k hk)
      linarith
    have hsum : ∑ k ∈ s, w021675 (A k) (B k) ≤ n * p * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by
      calc ∑ k ∈ s, w021675 (A k) (B k) ≤ ∑ k ∈ s, (A k * Real.log (256 / ε) + B k * (2 * o)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact w959942 _ w308160
    have w770460 : Real.log (1 / τ) ≤ Real.log m - Real.log p := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ w551961 hp]; linarith
    have w618899 : p * Real.log (256 / ε) ≤ o * (p * (Real.log m - Real.log p)) := by
      have := mul_le_mul_of_nonneg_left (w463900.trans (mul_le_mul_of_nonneg_left w770460 w116903.le)) hp.le
      linarith
    have w347809 := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * o)
    have e1 := mul_le_mul_of_nonneg_left w618899 hN
    have e2 : (n : ℝ) * θ * p * o ≤ n * p * o / 16 := by
      have : 0 ≤ (n : ℝ) * p * o := by positivity
      nlinarith
    have w694113 : 0 ≤ (n : ℝ) * p * o := by positivity
    nlinarith [e1, e2, w694113, w347809, hsum]
  ·
    set ξ := θ / τ + 2 * θ with w705032
    have w218222 : 0 < ξ := by positivity
    have w689478 : Real.log (1 / (1 - ξ)) ≤ 2 * ξ := w314960 w218222.le hξ
    have w308160 : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (by rw [le_div_iff₀ w218222]; linarith)
    have step : ∀ k ∈ s, w021675 (A k) (B k) ≤ A k * (2 * ξ) + B k * Real.log (1 / ξ) := by
      intro k hk
      have h1 := w578406 (w671926 k hk) (hB0 k hk) (by linarith : (0 : ℝ) < 1 - ξ) (by linarith)
      rw [sub_sub_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left w689478 (w671926 k hk)
      linarith
    have w027814 : ∑ k ∈ s, B k ≤ n * (ξ * p) := by
      have w262168 : m * θ ≤ θ / τ * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ w551961]; nlinarith
      have : (n : ℝ) * m * w ≤ n * (θ / τ * p) := by
        calc (n : ℝ) * m * w ≤ n * m * θ := by gcongr
          _ = n * (m * θ) := by ring
          _ ≤ _ := by gcongr
      rw [w705032]; nlinarith
    have hsum : ∑ k ∈ s, w021675 (A k) (B k) ≤ n * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) := by
      calc ∑ k ∈ s, w021675 (A k) (B k) ≤ ∑ k ∈ s, (A k * (2 * ξ) + B k * Real.log (1 / ξ)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * (2 * ξ) + (∑ k ∈ s, B k) * Real.log (1 / ξ) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact w959942 _ (by positivity)
    have hφ : w754288 ξ = ξ * (1 + Real.log (1 / ξ)) := by
      unfold w754288; rw [one_div, Real.log_inv]; ring
    rw [hφ] at w564164
    have e1 : (n : ℝ) * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) ≤ n * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) := by
      have : 0 ≤ (n : ℝ) * p * ξ * Real.log (1 / ξ) := by positivity
      nlinarith
    have e2 : (n : ℝ) * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) ≤ n * p * (ε / 256) :=
      mul_le_mul_of_nonneg_left w564164 (by positivity)
    have w694113 : 0 ≤ (n : ℝ) * p * (Real.log m - Real.log p) := by positivity
    have w033666 : 0 ≤ (n : ℝ) * (m * w) := by positivity
    have w574061 : 0 ≤ ε / 256 := by positivity
    nlinarith [mul_nonneg w574061 w694113, mul_nonneg w574061 w033666]

theorem w319380 {ε θ : ℝ} (hε : 0 < ε) (w316566 : ε ≤ 1) (hθ : w804705 ε θ) (s : Finset ℤ) (n : ℕ)
    (hs : s.card = n) (A B C D : ℤ → ℝ) (p m w : ℝ) (w671926 : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k)
    (w819175 : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (w626069 : ∀ k ∈ s, A k ≤ p) (w866059 : ∀ k ∈ s, D k ≤ m)
    (hp0 : 0 ≤ p) (w527694 : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p)
    (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, (w021675 (A k) (B k) + w021675 (C k) (D k)) ≤
      ε / 128 * n * (m * w754288 (p / m) + m * w) := by
  obtain ⟨w965683, w212041, w250063, τ, w551961, -, w463900, hξ, w564164⟩ := hθ
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst hp
    have hA : ∀ k ∈ s, A k = 0 := fun k hk => le_antisymm (w626069 k hk) (w671926 k hk)
    have hCs : ∑ k ∈ s, C k ≤ 0 := by simpa using hC
    have hC' : ∀ k ∈ s, C k = 0 := fun k hk =>
      le_antisymm ((Finset.single_le_sum w819175 hk).trans hCs) (w819175 k hk)
    have hz : ∑ k ∈ s, (w021675 (A k) (B k) + w021675 (C k) (D k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hA k hk, hC' k hk, w021675]
    rw [hz]
    have hm0 : 0 ≤ m := w527694
    simp only [zero_div, w754288, zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  · have hm : 0 < m := lt_of_lt_of_le hp w527694
    have hCD := w564087 s n hs C D w819175 hD0 w866059 w965683 w212041 hp w527694 hC
    have hAB := w843184 s n hs A B w671926 hB0 w626069 hε w316566 w965683 w212041 w551961 w463900 hξ w564164 hp w527694 hw0 hw hB
    rw [sum_add_distrib]
    have hM : p ≤ m * w754288 (p / m) := by
      have hφ2 : m * w754288 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
        unfold w754288
        rw [Real.log_div hp.ne' hm.ne']
        field_simp
        ring
      have hL2 : 0 ≤ Real.log m - Real.log p := by
        have := Real.log_le_log hp w527694
        linarith
      rw [hφ2]
      nlinarith
    set M := m * w754288 (p / m)
    have w715728 : 0 ≤ (n : ℝ) * M := mul_nonneg hN (hp.le.trans hM)
    have h1 := mul_le_mul_of_nonneg_right w250063 w715728
    have hmw : 0 ≤ (n : ℝ) * (m * w) := by positivity
    nlinarith [h1, w715728, hmw]

end w387988.w898504.w182476
