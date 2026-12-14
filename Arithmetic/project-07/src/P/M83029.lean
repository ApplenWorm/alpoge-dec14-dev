module
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428.w362550
open Finset

def w650713 (γ : ℕ → ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * u ^ i * v ^ j

def w593185 (γ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4,
    γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)

def w476273 (γ : ℕ → ℕ → ℝ) (W : ℕ) : Prop := ∀ i j, γ i j ≠ 0 → 12 * i + 18 * j ≤ W

def w560409 (γ : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range 5, ∑ j ∈ range 4, |γ i j| * 2 ^ i * 2 ^ j

def w211738 (γ : ℕ → ℕ → ℝ) (N : ℕ) (u v m t : ℝ) : ℝ :=
  ∑ k ∈ range 5, ∑ l ∈ range 4, if k + l < N then w593185 γ k l u v * m ^ l * t ^ (k + l) else 0

theorem w558051 (γ : ℕ → ℕ → ℝ) (u v : ℝ) :
    w593185 γ 0 0 u v = w650713 γ u v := by
  simp [w593185, w650713]

theorem w767856 {i n : ℕ} (hi : i < n) (x y : ℝ) :
    (x + y) ^ i = ∑ k ∈ range n, (i.choose k : ℝ) * x ^ (i - k) * y ^ k := by
  rw [add_comm, add_pow]
  have hsub : range (i + 1) ⊆ range n := range_subset_range.2 (by omega)
  rw [← sum_subset hsub]
  · exact sum_congr rfl fun k _ => by ring
  · intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem w049632 (γ : ℕ → ℕ → ℝ) (u v a b : ℝ) :
    w650713 γ (u + a) (v + b) =
      ∑ k ∈ range 5, ∑ l ∈ range 4, w593185 γ k l u v * a ^ k * b ^ l := by
  unfold w650713 w593185
  calc ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * (u + a) ^ i * (v + b) ^ j
      = ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ k ∈ range 5, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        rw [w767856 (mem_range.1 hi), w767856 (mem_range.1 hj), mul_assoc,
          sum_mul_sum, mul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ = ∑ i ∈ range 5, ∑ k ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ l ∈ range 4, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ l ∈ range 4, ∑ i ∈ range 5, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, sum_mul]

theorem w943494 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : w476273 γ W) {k l : ℕ}
    (w794563 : W < 12 * k + 18 * l) (u v : ℝ) : w593185 γ k l u v = 0 := by
  unfold w593185
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simp [Nat.choose_eq_zero_of_lt hk]
  by_cases hl : j < l
  · simp [Nat.choose_eq_zero_of_lt hl]
  omega

theorem w447574 (γ : ℕ → ℕ → ℝ) : 0 ≤ w560409 γ := by
  unfold w560409
  positivity

theorem w060024 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : w476273 γ W) {i j : ℕ} (hi : i < 5)
    (hj : j < 4) (k l : ℕ) {K s u v : ℝ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (w573381 : |v| ≤ K * s ^ 18) :
    |γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)| ≤
      |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hR : 0 ≤ |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by positivity
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simpa [Nat.choose_eq_zero_of_lt hk] using hR
  by_cases hl : j < l
  · simpa [Nat.choose_eq_zero_of_lt hl] using hR
  have hc1 : (i.choose k : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i k
  have w009678 : (j.choose l : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j l
  have hu' : |u| ^ (i - k) ≤ (K * s ^ 12) ^ (i - k) := pow_le_pow_left₀ (abs_nonneg _) hu _
  have hv' : |v| ^ (j - l) ≤ (K * s ^ 18) ^ (j - l) := pow_le_pow_left₀ (abs_nonneg _) w573381 _
  have w430520 : K ^ (i - k + (j - l)) ≤ K ^ 7 := pow_le_pow_right₀ hK (by omega)
  have w671154 : s ^ (12 * (i - k) + 18 * (j - l)) ≤ s ^ (W - 12 * k - 18 * l) :=
    pow_le_pow_right₀ hs (by omega)
  have w046396 : (K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l) =
      K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
    ring
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
  calc |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * |u| ^ (i - k) * |v| ^ (j - l)
      = |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * (|u| ^ (i - k) * |v| ^ (j - l)) := by
        ring
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * ((K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l)) := by
        gcongr
    _ = |γ i j| * 2 ^ i * 2 ^ j * (K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l))) := by
        rw [w046396]
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * (K ^ 7 * s ^ (W - 12 * k - 18 * l)) := by
        gcongr
    _ = _ := by ring

theorem w422631 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : w476273 γ W) (k l : ℕ) {K s u v : ℝ}
    (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12) (w573381 : |v| ≤ K * s ^ 18) :
    |w593185 γ k l u v| ≤ w560409 γ * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  unfold w593185 w560409
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact w060024 h (mem_range.1 hi) (mem_range.1 hj) k l hK hs hu w573381

theorem w997168 {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : w476273 γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (w573381 : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) {k l : ℕ} (hl : l < 4) :
    |w593185 γ k l u v * t ^ k * (m * t) ^ l -
        (if k + l < N then w593185 γ k l u v * m ^ l * t ^ (k + l) else 0)| ≤
      w560409 γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have w262360 : 0 ≤ L := by linarith
  have hB := w447574 γ
  have hR : 0 ≤ w560409 γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by positivity
  by_cases w794563 : k + l < N
  · simp only [w794563, ↓reduceIte]
    have hz : w593185 γ k l u v * t ^ k * (m * t) ^ l -
        w593185 γ k l u v * m ^ l * t ^ (k + l) = 0 := by ring
    rw [hz, abs_zero]
    exact hR
  simp only [w794563, ↓reduceIte, sub_zero]
  by_cases hw : W < 12 * k + 18 * l
  · rw [w943494 h hw, zero_mul, zero_mul, abs_zero]
    exact hR
  have hT := w422631 h k l hK hs hu w573381
  have hm' : |m| ^ l ≤ L ^ 3 * s ^ (6 * l) := by
    calc |m| ^ l ≤ (L * s ^ 6) ^ l := pow_le_pow_left₀ (abs_nonneg _) hm _
      _ = L ^ l * s ^ (6 * l) := by rw [mul_pow, ← pow_mul]
      _ ≤ L ^ 3 * s ^ (6 * l) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) (by positivity)
  have ht' : |t| ^ (k + l - N) ≤ (s ^ 12) ^ (k + l - N) := pow_le_pow_left₀ (abs_nonneg _) ht _
  have w354342 : W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N) = W - 12 * N := by omega
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_mul]
  calc |w593185 γ k l u v| * |t| ^ k * (|m| * |t|) ^ l
      = |w593185 γ k l u v| * |m| ^ l * (|t| ^ N * |t| ^ (k + l - N)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : N ≤ k + l), mul_pow, pow_add]
        ring
    _ ≤ (w560409 γ * K ^ 7 * s ^ (W - 12 * k - 18 * l)) * (L ^ 3 * s ^ (6 * l)) *
          (|t| ^ N * (s ^ 12) ^ (k + l - N)) := by
        gcongr
    _ = w560409 γ * K ^ 7 * L ^ 3 * |t| ^ N *
          s ^ (W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N)) := by
        rw [← pow_mul, pow_add, pow_add]
        ring
    _ = _ := by rw [w354342]

theorem w675966 {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : w476273 γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (w573381 : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) :
    |w650713 γ (u + t) (v + m * t) - w211738 γ N u v m t| ≤
      20 * w560409 γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  rw [w049632]
  unfold w211738
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc |∑ k ∈ range 5, ∑ l ∈ range 4, (w593185 γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then w593185 γ k l u v * m ^ l * t ^ (k + l) else 0)|
      ≤ ∑ k ∈ range 5, ∑ l ∈ range 4, |w593185 γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then w593185 γ k l u v * m ^ l * t ^ (k + l) else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k ∈ range 5, ∑ l ∈ range 4,
          w560409 γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) :=
        sum_le_sum fun k _ => sum_le_sum fun l hl =>
          w997168 h hN hK hL hs hu w573381 hm ht (mem_range.1 hl)
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

theorem w544949 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    w211738 γ 1 u v m t = w650713 γ u v := by
  simp [w211738, sum_range_succ, w558051]

theorem w553253 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    w211738 γ 2 u v m t =
      w650713 γ u v + (w593185 γ 1 0 u v + w593185 γ 0 1 u v * m) * t := by
  simp [w211738, sum_range_succ, w558051]
  ring

theorem w111321 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    w211738 γ 3 u v m t =
      w650713 γ u v + (w593185 γ 1 0 u v + w593185 γ 0 1 u v * m) * t +
        (w593185 γ 2 0 u v + w593185 γ 1 1 u v * m + w593185 γ 0 2 u v * m ^ 2) *
          t ^ 2 := by
  simp [w211738, sum_range_succ, w558051]
  ring

theorem w829128 (γ δ : ℕ → ℕ → ℝ) (u v : ℝ) :
    w650713 (γ + δ) u v = w650713 γ u v + w650713 δ u v := by
  simp only [w650713, Pi.add_apply, add_mul, sum_add_distrib]

theorem w303758 (γ δ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) :
    w593185 (γ + δ) k l u v = w593185 γ k l u v + w593185 δ k l u v := by
  simp only [w593185, Pi.add_apply, add_mul, sum_add_distrib]

theorem w476273.add {γ δ : ℕ → ℕ → ℝ} {W : ℕ} (hγ : w476273 γ W) (hδ : w476273 δ W) :
    w476273 (γ + δ) W := by
  intro i j hij
  by_cases h0 : γ i j = 0
  · refine hδ i j fun hd => hij ?_
    simp [h0, hd]
  · exact hγ i j h0

theorem w476273.mono {γ : ℕ → ℕ → ℝ} {W W' : ℕ} (h : w476273 γ W) (hW : W ≤ W') :
    w476273 γ W' :=
  fun i j hij => (h i j hij).trans hW

end w439130.v648205.w626428.w362550
