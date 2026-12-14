module
public import P.M14122
public import P.M17136
public import P.M19210
public import P.M46844
public import P.M72006
public import P.M27173

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743.w904927
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.w665743 w920300.w665743.w578811

def w714661 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS w430135 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ w430135 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : w178017) (sc sc' : w816080) (h : ℝ) (k₀ : ℤ), v232698 w430135 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc' →
      w864537 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → w695342 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ w056248 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → w875043 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ w056248 → (2 : ℝ) ^ w056248 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      w330231 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (w300169 e₀ w056248) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      w992209 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (w300169 e₀ w056248) E ρ o ε →
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧ 0 ≤ ε₁ ∧
        o₁ + (ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T) *
              Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) +
            2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤
          x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (v568754 w sc' (h * Real.exp (-(k₀ * η))) η
          (fun β : Fin N × Fin r × Fin M' => w189047.w225257 fun k => g β.1 k - β.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

set_option maxHeartbeats 800000 in
theorem w515516 : w714661 := by
  obtain ⟨cd, w551031⟩ := w678404
  obtain ⟨cr, hres⟩ := w581474
  refine ⟨cd + cr + 10000, fun c₄ hc₄ A a₄ ce cS w430135 hce w645461 B => ⟨100 * (|B| + cd + cr + 100), ?_⟩⟩
  intro x hx η w458178 w387727 n hn1 hnx w sc sc' h k₀ w181343 hk₀ w324407 hn' hT' hY' w681963 w282965 w352591 hsup q _ w423175 hq3
    r N M' g e₀ w056248 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM w685318 hg w463900 w220735 w609896 w076856 w400209 w401770 w653026 w116903 w122121 hε0 w316566
    hD hR st
  rw [← hT'] at w463900 w220735 w609896 w122121
  have w082438 : x ^ w430135 ≤ sc'.T := by rw [hT']; exact w181343.w487912
  have w224057 : (10 : ℝ) ^ 12 ≤ sc'.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) w282965.1
  have w857782 : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) w224057
  have w404670 : (0 : ℝ) < sc'.T := lt_of_lt_of_le one_pos w857782
  have w206302 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) w458178.le
  have w603626 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have w119855 : 1 ≤ h * Real.exp (-(k₀ * η)) := le_trans (one_le_pow₀ w857782) w352591.w712866
  have w606593 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have w133326 : 0 < h := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith [Real.exp_pos (-(k₀ * η))]
    calc h * Real.exp (-(k₀ * η)) ≤ h * 1 := mul_le_mul_of_nonneg_left w603626 w133326.le
      _ = h := mul_one h
  generalize hH : h * Real.exp (-(k₀ * η)) = H at st w352591 hsup hD w606593 w119855
  have hB0 := abs_nonneg B
  have w120882 : (0 : ℝ) ≤ cd := Nat.cast_nonneg _
  have w362347 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hx0 : 10000 + 100 * |B| + 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have w424931 : ∀ k : ℕ, 100 * x ^ k ≤ x ^ k * x := fun k => by
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ x by linarith) (pow_nonneg hxpos.le k)
    linarith
  have w764911 : 100 * |B| ≤ x := by linarith
  have w524123 : 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have w318454 : x ^ c₄ ≤ sc'.T := w352591.w487912
  have hHT : sc'.T ^ c₄ ≤ H := w352591.w712866
  have w837082 := w920300.v599355.w249047 w352591 hxpos
  have w081581 : (1 : ℝ) ≤ c₄ := by exact_mod_cast (by omega : 1 ≤ c₄)
  have w500217 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have w804746 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have w188413 : sc'.T ≤ H * sc'.T := le_mul_of_one_le_left w404670.le w119855
  have w616052 : 1 ≤ H * sc'.T := w857782.trans w188413
  have w974213 : 0 ≤ Real.log (H * sc'.T) := Real.log_nonneg w616052
  have w434634 : B * Real.log x ≤ |B| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) w804746).trans (mul_le_mul_of_nonneg_left w500217 hB0)
  have w261700 : Real.log (H * sc'.T) ≤ |B| * x := by
    have := mul_le_mul_of_nonneg_right w081581 w974213
    linarith
  have w182608 : 0 ≤ Real.log sc'.T := Real.log_nonneg w857782
  have w272055 : Real.log sc'.T ≤ |B| * x := (Real.log_le_log w404670 w188413).trans w261700
  have w791238 : 30 * (|B| * x) ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 30 * |B| ≤ x by linarith) hxpos.le
    linarith
  have w749456 : sc'.T ^ 14 ≤ H := le_trans (pow_le_pow_right₀ w857782 (show 14 ≤ c₄ by omega)) hHT
  have w375737 : 10000 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) ≤ w430135 := le_trans (Nat.mul_le_mul (by omega) (by omega)) w645461
  have hu : x ^ (10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1)) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have := w479346 hx1 w404670 _ 1000 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) * 1000 ≤ w430135 by omega)) w082438)
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = 1 / 1000 by norm_num] at this
  have hw : x ^ (⌈A⌉₊ + ⌈a₄⌉₊ + 6) ≤ sc'.T ^ (1 / 243 : ℝ) := by
    have := w479346 hx1 w404670 _ 243 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show (⌈A⌉₊ + ⌈a₄⌉₊ + 6) * 243 ≤ w430135 by omega)) w082438)
    rwa [show ((243 : ℕ) : ℝ)⁻¹ = 1 / 243 by norm_num] at this
  have w682630 : (1 : ℝ) ≤ x ^ ⌈a₄⌉₊ := one_le_pow₀ hx1
  have hua : x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    rw [← pow_add, ← pow_add]
    exact le_trans (pow_le_pow_right₀ hx1 (show ⌈a₄⌉₊ + ⌈a₄⌉₊ + 9 ≤ 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) by omega)) hu
  have w717890 : 1 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ := one_le_mul_of_one_le_of_one_le w682630 w682630
  have w251914 : x ^ 9 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 := le_mul_of_one_le_left (by positivity) w717890
  have hu0 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := by positivity
  have w070823 : 3 * sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := w187392 w404670 (by
    linarith [w424931 1, w424931 2, pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num)])
  have w103913 : (1 : ℝ) ≤ ((N * M' : ℕ) : ℝ) := by exact_mod_cast (by simpa using Nat.mul_le_mul hN hM' : 1 ≤ N * M')
  have w093696 : x ^ a₄ ≤ x ^ ⌈a₄⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a₄)
  have hX1 : (1 : ℝ) ≤ x ^ a₄ := w103913.trans hNM
  have w107586 : (n : ℝ) ≤ x :=
    hnx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans (Real.rpow_one x).le)
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have w701365 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have w258206 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w039680 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w181839 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * r := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w594813 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hcF : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) ≤ ((N * M' : ℕ) : ℝ) * n := by
    have h1 : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    have h2 : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have w938694 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ a₄ * (2 * x) := by
    rw [w039680]
    exact mul_le_mul hNM (by linarith) (by positivity) (by positivity)
  have w775050 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ ⌈a₄⌉₊ * (2 * x) :=
    w938694.trans (mul_le_mul_of_nonneg_right w093696 (by positivity))
  have w993815 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := by
    rw [w039680, w181839]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w204138 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ x ^ a₄ * x := by
    rw [w181839]
    exact mul_le_mul hNM (hrn.trans w107586) (by positivity) (by positivity)
  have w435702 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin r × Fin M') := by
    rw [w181839]
    exact one_le_mul_of_one_le_of_one_le w103913 w701365
  have w133111 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin n × Fin M') := by
    rw [w594813]
    exact one_le_mul_of_one_le_of_one_le w103913 w258206
  have w217865 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ≤ x ^ ⌈a₄⌉₊ * x := by
    rw [w594813]
    exact mul_le_mul (hNM.trans w093696) w107586 (by positivity) (by positivity)
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w437485 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have w356582 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have w621946 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have w041779 : Real.log q + 10 * Real.log sc'.T ≤ (w056248 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) w220735
    rw [Real.log_mul w190203.ne' (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have w269080 : (w056248 : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc'.T := by
    have := Real.log_le_log (by positivity) w609896
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) w190203.ne', Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  push_cast at w463900
  have w904562 : 0 ≤ (cF : ℝ) * Real.log sc'.T := mul_nonneg (Nat.cast_nonneg _) w182608
  have w848723 : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg _
  have w691601 : (e₀ : ℝ) * Real.log 2 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left w437485.le w848723
    linarith
  have w842238 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ (e₀ : ℝ) * Real.log 2 := by linarith
  have w140654 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ x ^ 2 := w842238.trans w691601
  have w223866 : (cS : ℝ) * Real.log sc'.T ≤ x ^ 2 := by
    have : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) w356582
    linarith
  have hlm : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (w674901 r (w300169 e₀ w056248) α) =
      ((w300169 e₀ w056248 α.2 : ℕ) : ℝ) * Real.log 2 := by
    intro α
    unfold w674901
    push_cast
    exact Real.log_pow _ _
  have w352252 := w424931 2
  have hx12 := w424931 1
  have w593114 := w424931 3
  have w888196 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (w674901 r (w300169 e₀ w056248) α) ≤ 2 * x ^ 3 := by
    intro α
    rw [hlm]
    unfold w300169
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have w833470 : ∀ α : (Fin N × Fin M') × Fin (r + 1),
      (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log (w674901 r (w300169 e₀ w056248) α) := by
    intro α
    rw [hlm]
    unfold w300169
    split_ifs
    · exact w842238
    · linarith
  have hqz : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (w674901 r (w300169 e₀ w056248) α) ≤ x ^ 4 :=
    fun α => (w888196 α).trans (by linarith [pow_nonneg hxpos.le 3])
  have w922698 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
  have w041468 : max (Real.log sc'.Y) 0 ≤ |B| * x := max_le (w352591.w771002.trans w434634) (by positivity)
  have w971163 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ x ^ 3 := by
    have h1 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ (3 * x) * (|B| * x) :=
      mul_le_mul (by linarith) w041468 (le_max_right _ _) (by positivity)
    have h2 : 3 * |B| * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : ((sc'.n : ℝ) + 2) * Real.log sc'.Y + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    rw [hn']
    have h1 : ((n : ℝ) + 2) * Real.log sc'.Y ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) w356582
    linarith
  have w371695 : 100 * x ^ 3 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [w424931 4, w424931 5, w424931 6, w424931 7, w424931 8, pow_nonneg hxpos.le 3, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6,
      pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have w547807 : x ^ 2 ≤ sc'.T := by linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hUT : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T / 4 := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hsupp := hsup r (by omega) (((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
    cS * Real.log sc'.T) (sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T) hlo hUT
  have w706548 : ∀ c : ℕ, c ≤ ce → sc'.e ≤ (sc'.T ^ c)⁻¹ := fun c hc => by
    rw [w681963, ← hT']
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hc)
  have hed : sc'.e ≤ (sc'.T ^ cd)⁻¹ := w706548 cd (by omega)
  have w270717 : sc'.e ≤ (sc'.T ^ cr)⁻¹ := w706548 cr (by omega)
  have w112801 : ∀ α : (Fin N × Fin M') × Fin (r + 1), (w323308 r (fun α : Fin N × Fin M' => g α.1) α).v364617 r 0 (w355499 η) :=
    w875955 w458178 (fun ℓ k hk => w685318 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k)
  have w831213 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ 2 * x ^ ⌈a₄⌉₊ * x ^ 5 := by
    have := mul_le_mul_of_nonneg_right w775050 (by positivity : (0 : ℝ) ≤ x ^ 4)
    linarith
  have w262342 : 2 * x ^ 5 ≤ x ^ 9 := by
    linarith [w424931 5, w424931 6, w424931 7, w424931 8, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have w745939 : x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hua
    have := mul_le_mul_of_nonneg_right w682630 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ 9)
    linarith
  have hcz : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine w831213.trans (le_trans ?_ w745939)
    have := mul_le_mul_of_nonneg_left w262342 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have w597591 : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by linarith
  have w518542 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T := hcz.trans w597591
  have w486323 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right w993815 (by positivity)) hcz
  have w861893 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T := w486323.trans w597591
  have w080981 : w142918 ((H * sc'.T) ^ 2) sc'.T (1 / sc'.T) :=
    w703336 w224057 (le_trans (pow_le_pow_right₀ w857782 (show 3 ≤ c₄ by omega)) hHT)
      (le_trans (pow_le_pow_right₀ w616052 (show 280 ≤ c₄ by omega)) w352591.w659948)
  have w339470 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have hs1 : (1 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := w435702.trans w993815
    have h1 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤
        x ^ ⌈a₄⌉₊ * (x ^ ⌈a₄⌉₊ * (2 * x)) :=
      mul_le_mul (w653026.trans w093696) ((hsq _ hs1).trans w775050) (Real.sqrt_nonneg _) (by positivity)
    refine h1.trans (le_trans ?_ hua)
    have h2 : 2 * x ≤ x ^ 9 := by
      have := pow_le_pow_right₀ hx1 (by norm_num : 2 ≤ 9)
      linarith [w424931 1]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊)
    linarith
  have w528665 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T / 2 := by linarith
  have w599816 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) + 1 / sc'.T ≤ sc'.T / 2 := by
    have : 1 / sc'.T ≤ 1 := (div_le_one w404670).mpr w857782
    linarith
  have w152520 : (0 : ℝ) ≤ H := by linarith
  have w068228 : ∀ s : ℕ, ((w300169 e₀ w056248 s : ℕ) : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    intro s
    unfold w300169
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have w557973 : w330231 H η r (fun α : Fin N × Fin M' => g α.1) (w300169 e₀ w056248) E ≤ H * sc'.T := by
    refine (w106499 (Λ := Fin N × Fin M') w152520 w458178 w387727 (fun α : Fin N × Fin M' => g α.1) (fun ℓ k => hg ℓ.1 k) (w300169 e₀ w056248) E (2 * x ^ 3) w068228).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ w152520
    have w359361 := mul_le_mul_of_nonneg_right (hrn.trans w107586) (pow_nonneg hxpos.le 3)
    have w911673 : 3 * (r : ℝ) * (2 * x ^ 3) + E ≤ 7 * x ^ 6 := by
      linarith [w424931 4, w424931 5, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5]
    have hc1 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * (3 * (r : ℝ) * (2 * x ^ 3) + E) ≤
        (x ^ ⌈a₄⌉₊ * (2 * x)) * (7 * x ^ 6) :=
      mul_le_mul w775050 w911673 (by positivity) (by positivity)
    have h7 : 14 * x ^ 7 ≤ x ^ 9 := by
      linarith [w424931 7, w424931 8, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
    have w009678 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have w716798 : 2 * 10 ^ 10 ≤ H * sc'.T := le_trans (by norm_num) (w224057.trans w188413)
  have w110786 : 2 * (H * sc'.T) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left w716798 (by linarith : (0 : ℝ) ≤ H * sc'.T)
    linarith
  have w296089 : w330231 H η r (fun α : Fin N × Fin M' => g α.1) (w300169 e₀ w056248) E ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have w477699 : Real.log ((H * sc'.T) ^ 2) ≤ x ^ 2 := by
    rw [Real.log_pow]
    push_cast
    linarith
  have w774282 : sc'.T ^ 7 ≤ H := le_trans (pow_le_pow_right₀ w857782 (show 7 ≤ 14 by norm_num)) w749456
  have w356118 : sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ sc'.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (w477699.trans w547807) (by positivity : (0 : ℝ) ≤ sc'.T ^ 6)
    linarith
  have w771497 : sc'.T ^ 7 ≤ H * sc'.T := w774282.trans (le_mul_of_one_le_right w152520 w857782)
  have w378662 : w330231 H η r (fun α : Fin N × Fin M' => g α.1) (w300169 e₀ w056248) E +
      sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have w908310 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (w674901 r (w300169 e₀ w056248) α) + 30 * Real.log sc'.T ≤
      sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    have := w888196 α
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hloc : ∀ c : ℕ, (c : ℝ) ≤ cd + cr → ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
      cS * Real.log sc'.T + (c + 30) * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun c hc => by
    have h1 : ((c : ℝ) + 30) * Real.log sc'.T ≤ x * (|B| * x) :=
      mul_le_mul (by linarith) w272055 w182608 (by linarith)
    have h2 : |B| * x * x ≤ x * x * x := by
      have := mul_le_mul_of_nonneg_right (by linarith : |B| ≤ x) (by positivity : (0 : ℝ) ≤ x * x)
      linarith
    have h3 : (r : ℝ) * Real.log 5 ≤ x * 4 := mul_le_mul (hrn.trans w107586) w621946 w356582 (by linarith)
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have w348151 := hloc cd (by linarith)
  have w536691 := hloc cr (by linarith)
  have w275866 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    have : 0 ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have w079495 : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hpos : 0 < Fintype.card (Fin N × Fin r × Fin M') := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hN (Nat.mul_pos hr1 hM')
  obtain ⟨s1, -, -⟩ := w551031 (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := w355499 η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (w480636 := 1 / sc'.T) (w452226 N r M') w282965 hed hsupp w112801
    w833470 hqz w922698 hcz w080981 w528665 w518542 w296089 w908310 w348151 w275866 w079495 hpos st
  have w712141 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log q := w140654.trans w423175
  have w610138 : ∀ a : Fin N × Fin r × Fin M', (q : ℝ) * sc'.T ^ 4 ≤
      (w674901 r (w300169 e₀ w056248) (w452226 N r M' (Sum.inl a)) : ℝ) := by
    intro a
    rw [w585253]
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) w220735
  have w842435 : 1 ≤ Fintype.card (Fin N × Fin r × Fin M') := hpos
  obtain ⟨s2, -, -⟩ := hres (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := w355499 η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (w480636 := 1 / sc'.T) (fun _ => q) w282965 w270717 hsupp
    (fun a => w112801 _) (fun a => w833470 _) (fun a => hqz _) w922698 w486323 w080981 w599816 w861893 w378662 (fun a => w908310 _) w536691 w275866
    w079495 w610138 (fun _ => w712141) w842435 s1
  have w788995 : (fun a : Fin N × Fin r × Fin M' =>
      w323308 r (fun α : Fin N × Fin M' => g α.1) (w452226 N r M' (Sum.inl a))) =
      fun β : Fin N × Fin r × Fin M' => w189047.w225257 fun k => g β.1 k - β.2.1 :=
    funext fun a => w149791 g a
  rw [w788995] at s2
  have w787560 : 0 ≤ o₁ sc' := by unfold o₁ w648824.v670591; positivity
  refine ⟨_, _, _, _, ?_, ?_, add_nonneg (add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) w787560) w787560, ?_, ⟨s2⟩⟩
  ·
    have h3 : 3 * sc'.T ^ 7 ≤ sc'.T ^ 14 := by
      have := pow_le_pow_right₀ w857782 (by norm_num : 8 ≤ 14)
      have w128852 := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ sc'.T by linarith) (pow_nonneg w404670.le 7)
      linarith
    linarith
  ·
    exact w281674 (by linarith) w764911 w857782 hX1 w653026 (w435702.trans w993815) w938694 w435702 w204138 w182608 w272055 hR
  ·
    have hcc : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 4 * Fintype.card (Fin N × Fin r × Fin M') := by
      rw [w039680, w181839]
      have := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 4 * r by linarith)
        (by positivity : (0 : ℝ) ≤ ((N * M' : ℕ) : ℝ))
      linarith
    exact w775751 ⌈A⌉₊ ⌈a₄⌉₊ (by linarith) w857782 hw hε0 w316566 (Nat.le_ceil A) w122121 (by unfold o₁ w648824.v670591; rfl) w133111 w217865
      (hcF.trans w594813.symm.le) (by linarith) hcc

end w920300.w665743.w904927
