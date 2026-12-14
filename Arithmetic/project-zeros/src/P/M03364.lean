module
public import P.M93831
public import P.M15923
public import P.M78423

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875.w680706

open w883580 w357961 w357961.w080701 w903466 w920300

def w115787 (T S Hx : ℝ) : ℝ :=
  S ^ 10 * (20 * Real.sqrt Hx * (1 + Real.log (Real.sqrt Hx / (1 / (4 * T * S ^ 10)))))

def w862294 (S Hx : ℝ) : ℝ := S ^ 10 * (2000 * (Real.sqrt Hx + 1))

def w313817 (w473844 T S M β n z t L D W ε w924442 w208879 o R : ℝ) : ℝ :=
  D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
    t * L * (w924442 + w208879 ^ 2 / (2 * S ^ 10)) + w473844 * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
    w862294 S (3 * z * M) +
    2000 * (R + w115787 T S (3 * z * M) + 4) * Real.log (32 * (R + w115787 T S (3 * z * M) + 4) * T)

theorem w030592 (w473844 : ℝ) (w686387 : 0 < w473844) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : w816080) (g : w566519) (S z : ℝ),
    w698470 c sc g S z → ∀ (σ : Type) [Fintype σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ),
    Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (R D o ε L W w924442 w208879 : ℝ), 1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ →
      0 ≤ ε → ε ≤ 1 → 0 ≤ L → L ≤ 2 * z → 0 ≤ W →
      w924442 ≤ 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) →
      0 ≤ w208879 → w208879 ≤ Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      2 * (R + w115787 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) ≤ 4 * sc.T ^ 2 ∧
      2 * (R + w115787 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) + 1 ≤
        2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
      w313817 w473844 sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (w887499 sc g) L D W ε w924442 w208879 o R ≤
        2 * g.β * sc.T ∧
      w313817 w473844 sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (w887499 sc g) L D W ε w924442 w208879 o R ≤
        D - W + ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := by
  refine ⟨10 ^ 6 + ⌈w473844⌉₊ + 40, fun c hc sc g S z w160648 σ _ N a q Ω hF hcard R D o ε L W w924442 w208879 hR1 hRT hD0 w509188
    w116903 ho hε0 w316566 w262360 hL hW w985184 w414347 w515559 => ?_⟩
  obtain ⟨⟨-, -⟩, w643445⟩ := w160648.w654594
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w706041 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w069357 : sc.T ^ c ≤ g.β := w643445.2.2.1
  have w814361 : 0 < g.β := by linarith
  obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hcard
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have hlo : 0 < sc.lo := lt_of_lt_of_le (pow_pos (mul_pos w814361 (by linarith)) c) w643445.2.2.2.1
  have hY : 0 < sc.Y := lt_of_lt_of_le hlo (le_trans (sc.w694196 P hP).1 (sc.w694196 P hP).2)
  have w190203 : (0 : ℝ) < q α :=
    lt_of_lt_of_le (mul_pos (pow_pos hY _) (pow_pos (mul_pos w814361 (by linarith)) c)) (hF.w131027 α)
  have w516914 : 0 < q α := by exact_mod_cast w190203
  have w976298 : (1 : ℝ) ≤ Ω α := by exact_mod_cast Nat.pos_of_dvd_of_pos (hF.w594112 α) w516914
  have w097701 : sc.T ^ c ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) w976298) (hF.w394479 α)
  have w772210 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9, sc.w487912]
  have w100591 : (c : ℝ) ≤ z := by
    calc (c : ℝ) ≤ c * Real.log sc.T := le_mul_of_one_le_right (by positivity) w772210
      _ = Real.log (sc.T ^ c) := (Real.log_pow sc.T c).symm
      _ ≤ Real.log (q α) := Real.log_le_log (by positivity) w097701
      _ ≤ z := hF.w221366 α
  have hcR : ((10 ^ 6 + ⌈w473844⌉₊ + 40 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
  push_cast at hcR
  have w007056 : (10 : ℝ) ^ 6 ≤ z := by linarith [(Nat.cast_nonneg ⌈w473844⌉₊ : (0 : ℝ) ≤ ⌈w473844⌉₊)]
  have w055033 : z ≤ S := w160648.w687568
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hST : S ^ 40 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hS1 (by omega)) w160648.w247389
  have w874779 : sc.T ^ 4 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 (by omega)) w069357
  have hCS : w473844 ≤ S := by linarith [Nat.le_ceil w473844]
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hM
  have w568529 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.w265841
  have hM1 : 1 ≤ M := by rw [hM]; push_cast; exact one_le_mul_of_one_le_of_one_le w568529 hN1
  have w463283 : M ≤ S * sc.T ^ (1 / 10 : ℝ) := by
    rw [hM]; push_cast
    exact mul_le_mul hF.card_le hF.w880545 (Nat.cast_nonneg _) (by linarith)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have hnz : (sc.n : ℝ) ≤ z := w160648.w804391
  have w846707 : 0 ≤ w887499 sc g := by unfold w887499; positivity
  have ht : w887499 sc g ≤ 2 * sc.n * g.β := by
    unfold w887499
    have := mul_le_mul_of_nonneg_left w160648.w419725 (by positivity : (0 : ℝ) ≤ sc.n * g.β)
    linarith
  obtain ⟨w659943, h1, h2⟩ := w856038.w428035 w007056 w055033 hST hM1 w463283 hR1 hRT
  have h4 := w557574.w301640 (C := w473844) (D := D) (w924442 := w924442) w686387 hCS w007056 w055033 hST w874779 hM1 hn1 hnz w846707 ht
    w262360 hL hW hε0 w316566 w116903 ho w985184 w414347 w515559 hR1 w659943 h1
  have w110434 : w313817 w473844 sc.T S M g.β sc.n z (w887499 sc g) L D W ε w924442 w208879 o R ≤
      D - W + M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := h4
  refine ⟨h1, h2, ?_, w110434⟩
  set x : ℝ := sc.T ^ (1 / 10 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have w709511 : x ^ 10 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have w224482 : S ^ 4 ≤ x := by
    refine (pow_le_pow_iff_left₀ (by positivity) hx0 (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
    rw [w709511, ← pow_mul]; exact hST
  have w372441 : (10 : ℝ) ^ 24 ≤ S ^ 4 := by
    calc (10 : ℝ) ^ 24 = ((10 : ℝ) ^ 6) ^ 4 := by norm_num
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hx1 : 21 ≤ x := by linarith
  have w751357 : 20 * ε * sc.n * z ^ 2 + 9 / z ≤ 21 * S ^ 3 := by
    have w922698 : 9 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have w273241 : ε * sc.n * z ^ 2 ≤ S ^ 3 := by
      calc ε * sc.n * z ^ 2 ≤ 1 * z * z ^ 2 := by gcongr
        _ = z ^ 3 := by ring
        _ ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) w055033 3
    linarith [one_le_pow₀ (n := 3) hS1]
  have hMb : M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ sc.T := by
    calc M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ (S * x) * (21 * S ^ 3) :=
          mul_le_mul w463283 w751357 (by positivity) (by positivity)
      _ = 21 * S ^ 4 * x := by ring
      _ ≤ x * x * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx1 w224482 (by positivity) hx0) hx0
      _ ≤ x ^ 10 := by
          have : x * x * x = x ^ 3 := by ring
          rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = sc.T := w709511
  have hb := mul_le_mul_of_nonneg_left hMb w814361.le
  have he : M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) = g.β * (M * (20 * ε * sc.n * z ^ 2 + 9 / z)) := by ring
  linarith

end w920300.w636875.w680706
