module

public import P.M18644
public import P.M44548
public import P.M54925
public import P.M98863
public import P.M49038
public import P.M50951

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w979443
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {N : w816164 M}

theorem w092650 {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.v286093 p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ j i : ℕ,
      w633124 (N.v688623 fun a => w615494 (w702044 p) (-1) (-1) i (w037675 p j a)) (C⁻¹ • y) (C⁻¹ • y) (i / (p : ℝ) ^ j) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨w230289, w050874⟩ : ∃ w230289 : ℝ, w230289 = |c| * p + 2 * |A| * (p : ℝ) ^ (D₀ + 1) + 1 := ⟨_, rfl⟩
  have w854885 : 0 < w230289 := by rw [w050874]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = w230289 := ⟨⟨w230289, w854885.le⟩, rfl⟩
  have w819175 : 0 < C := NNReal.coe_pos.mp (hC ▸ w854885)
  refine ⟨C, w819175, fun j i => ?_⟩
  have w424931 : ∀ a, (C⁻¹ • y).step a = y.step (w230289 * a) := by
    intro a
    rw [w560912.w927538 (inv_ne_zero w819175.ne')]
    congr 1
    rw [NNReal.coe_inv, hC, div_inv_eq_mul, mul_comm]
  have w855329 : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 j
  unfold w633124
  intro a
  rw [w424931, w424931]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  ·
    have hφ : (N.v688623 fun a => w615494 (w702044 p) (-1) (-1) 0 (w037675 p j a)) = 1 := by
      rw [show (fun a => w615494 (w702044 p) (-1) (-1) 0 (w037675 p j a)) =
          fun a => (((1 : (w702044 p)ˣ) : w702044 p)) ^ w037675 p j a from funext fun a => by simp [w615494]]
      exact N.w447978 p j
    rw [hφ, v747052.Sub.w830938]
    simp
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log p i + 1 := ⟨_, rfl⟩
  have hik : i < p ^ k := hk ▸ Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt i
  have hki : p ^ (k - 1) ≤ i := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p hi.ne'
  have w578897 : 1 ≤ k := by omega
  have hpk : (p : ℝ) ^ k ≤ p * i := by
    have h : p ^ k ≤ p * i := by
      rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left p hki
    exact_mod_cast h
  by_cases hj : k + D₀ ≤ j
  ·
    obtain ⟨D, hD⟩ : ∃ D, D = j - k := ⟨_, rfl⟩
    have w185804 : j = D + k := by omega
    have hper : w949109 p D fun a => w615494 (w702044 p) (-1) (-1) i (w037675 p j a) := by
      intro b
      have hfl : w037675 p j (b + 1 / (p : ℝ) ^ D) = w037675 p j b + ((p ^ k : ℕ) : ℤ) := by
        unfold w037675
        have e : (b + 1 / (p : ℝ) ^ D) * (p : ℝ) ^ j = b * (p : ℝ) ^ j + ((p ^ k : ℕ) : ℝ) := by
          rw [w185804, pow_add]
          push_cast
          field_simp
        rw [e, Int.floor_add_natCast]
      beta_reduce
      rw [hfl]
      unfold w615494
      have h := w072085.w744038 (w702044 p) p (-1 * (w037675 p j b + ((p ^ k : ℕ) : ℤ)) + -1) hik
      rw [show -1 * (w037675 p j b + ((p ^ k : ℕ) : ℤ)) + -1 + ((p ^ k : ℕ) : ℤ) = -1 * w037675 p j b + -1 by ring] at h
      exact h.symm
    have w983679 : w481656 fun a => w615494 (w702044 p) (-1) (-1) i (w037675 p j a) :=
      (w307823.w117665 p j).map _
    have w800729 := hfp D (by omega) _ w983679 hper (w230289 * a)
    refine w800729.trans (y.anti ?_)
    have w883164 : (p : ℝ) ^ j = (p : ℝ) ^ D * (p : ℝ) ^ k := by rw [w185804, pow_add]
    have w787179 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos hp0 D
    have h1 : c / (p : ℝ) ^ D = c * (p : ℝ) ^ k / (p : ℝ) ^ j := by
      rw [w883164]
      field_simp
    have h2 : c * (p : ℝ) ^ k ≤ w230289 * i := by
      have hc1 : c * (p : ℝ) ^ k ≤ |c| * (p : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have w009678 : |c| * (p : ℝ) ^ k ≤ |c| * (p * i) := mul_le_mul_of_nonneg_left hpk (abs_nonneg c)
      have hc3 : |c| * p ≤ w230289 := by rw [w050874]; nlinarith [abs_nonneg A, pow_pos hp0 (D₀ + 1)]
      have w802658 : (0 : ℝ) ≤ i := by positivity
      nlinarith
    have h3 : c / (p : ℝ) ^ D ≤ w230289 * (i / (p : ℝ) ^ j) := by
      rw [h1, mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 w855329.le
    nlinarith
  ·
    have hjk : j ≤ (k - 1) + D₀ := by omega
    have hpj : (p : ℝ) ^ j ≤ i * (p : ℝ) ^ D₀ := by
      have h : p ^ j ≤ i * p ^ D₀ :=
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hjk).trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hki)
      exact_mod_cast h
    have w619423 : 2 * A < w230289 * (i / (p : ℝ) ^ j) := by
      have w883164 : (0 : ℝ) < (p : ℝ) ^ D₀ := pow_pos hp0 D₀
      have hq : (1 : ℝ) / (p : ℝ) ^ D₀ ≤ i / (p : ℝ) ^ j := by
        rw [div_le_div_iff₀ w883164 w855329]
        linarith
      have w084730 : w230289 / (p : ℝ) ^ D₀ ≤ w230289 * (i / (p : ℝ) ^ j) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hq w854885.le
      have hCA : 2 * A < w230289 / (p : ℝ) ^ D₀ := by
        rw [lt_div_iff₀ w883164, w050874, pow_succ]
        have hA : 2 * A ≤ 2 * |A| := by linarith [le_abs_self A]
        have e1 : 2 * A * (p : ℝ) ^ D₀ ≤ 2 * |A| * (p : ℝ) ^ D₀ := mul_le_mul_of_nonneg_right hA w883164.le
        have e2 : 0 ≤ 2 * |A| * (p : ℝ) ^ D₀ * ((p : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by positivity) w883164.le) (by linarith)
        have w694113 : 0 ≤ |c| * (p : ℝ) := by positivity
        nlinarith
      linarith
    by_cases w800715 : w230289 * (a - i / (p : ℝ) ^ j) < -A
    · rw [htop _ w800715]
      exact le_top
    · have w974735 : A < w230289 * a := by nlinarith
      rw [hbot _ w974735, v747052.Sub.w257148]
      exact bot_le

end w920300.w047857.w979443
