module
public import P.M38405
public import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section
namespace w439130.w611278.Dual
open Polynomial
open scoped NNReal

namespace w727714

variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem w529597 (u : Valuation E ℝ≥0) :
    ∃ O : ValuationSubring F, ∀ a : E, algebraMap E F a ∈ O ↔ u a ≤ 1 := by
  obtain ⟨O, hO, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap E F).comp u.valuationSubring.subtype)
  refine ⟨O, fun a => ⟨fun ha => ?_, fun ha => hO ⟨a, ha⟩⟩⟩
  by_contra h1
  push_neg at h1
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h1
  have hinv : u a⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  let b : u.valuationSubring := ⟨a⁻¹, hinv.le⟩
  have hunit : IsUnit (((algebraMap E F).comp u.valuationSubring.subtype).codRestrict O.toSubring hO b) := by
    refine IsUnit.of_mul_eq_one (⟨algebraMap E F a, ha⟩ : O.toSubring) ?_
    ext
    simp [b, ha0]
  obtain ⟨c, hc⟩ := (hloc.map_nonunit b hunit).exists_right_inv
  have h2 : u a⁻¹ * u c = 1 := by
    rw [← map_mul]
    have := congrArg Subtype.val hc
    simp only [b] at this
    rw [show a⁻¹ * (c : E) = 1 from this, map_one]
  have hc1 : u c ≤ 1 := c.2
  have : u a⁻¹ * u c < 1 := lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hc1) hinv
  exact this.ne h2

theorem w686923 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation F Γ₀) {x : F} (hx : x ≠ 0)
    {c d : E} (hc : c ≠ 0) {i j : ℕ} (hji : j < i)
    (h : w (algebraMap E F c * x ^ i) = w (algebraMap E F d * x ^ j)) :
    w (x ^ (i - j)) = w (algebraMap E F (d / c)) := by
  have w713276 : w (algebraMap E F c * x ^ j) ≠ 0 :=
    (Valuation.ne_zero_iff w).2 (mul_ne_zero ((_root_.map_ne_zero _).2 hc) (pow_ne_zero _ hx))
  refine mul_right_cancel₀ w713276 ?_
  rw [← map_mul, ← map_mul]
  have e1 : x ^ (i - j) * (algebraMap E F c * x ^ j) = algebraMap E F c * x ^ i := by
    rw [mul_left_comm, pow_sub_mul_pow x hji.le]
  have e2 : algebraMap E F (d / c) * (algebraMap E F c * x ^ j) = algebraMap E F d * x ^ j := by
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ d hc]
  rw [e1, e2]
  exact h

theorem v560693 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation F Γ₀) {x : F}
    (hx : IsAlgebraic E x) : ∃ n : ℕ, n ≠ 0 ∧ ∃ a : E, w (x ^ n) = w (algebraMap E F a) := by
  classical
  by_cases hx0 : x = 0
  · exact ⟨1, one_ne_zero, 0, by simp [hx0]⟩
  obtain ⟨p, hp0, hpx⟩ := hx
  let f : ℕ → F := fun i => algebraMap E F (p.coeff i) * x ^ i
  have hsum : ∑ i ∈ p.support, f i = 0 := by
    rw [← hpx, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  obtain ⟨j, hj, hmax⟩ := p.support.exists_max_image (fun i => w (f i)) (nonempty_support_iff.2 hp0)
  have w316654 : w (f j) ≠ 0 :=
    (Valuation.ne_zero_iff w).2 (mul_ne_zero ((_root_.map_ne_zero _).2 (mem_support_iff.1 hj)) (pow_ne_zero _ hx0))
  by_contra hno
  push_neg at hno
  have hlt : ∀ i ∈ p.support \ {j}, w (f i) < w (f j) := by
    intro i hi
    obtain ⟨hi, hij⟩ := Finset.mem_sdiff.1 hi
    rw [Finset.mem_singleton] at hij
    refine lt_of_le_of_ne (hmax i hi) fun heq => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hno _ (Nat.sub_ne_zero_of_lt h) _ (w686923 w hx0 (mem_support_iff.1 hj) h heq.symm)
    · exact hno _ (Nat.sub_ne_zero_of_lt h) _ (w686923 w hx0 (mem_support_iff.1 hi) h heq)
  have := w.map_sum_eq_of_lt hj hlt
  rw [hsum, map_zero] at this
  exact w316654 this.symm

theorem w290215 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (u : Valuation E ℝ≥0)
    (w : Valuation F Γ₀) (hequiv : ∀ a b : E, w (algebraMap E F a) ≤ w (algebraMap E F b) ↔ u a ≤ u b)
    {x y : F} {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {a b : E} {t s : ℝ≥0}
    (hx : w (x ^ n) = w (algebraMap E F a)) (ht : t ^ n = u a)
    (hy : w (y ^ k) = w (algebraMap E F b)) (hs : s ^ k = u b) : w x ≤ w y ↔ t ≤ s := by
  have hnk : n * k ≠ 0 := mul_ne_zero hn hk
  have e1 : w x ^ (n * k) = w (algebraMap E F (a ^ k)) := by
    rw [map_pow, map_pow, ← hx, map_pow, pow_mul]
  have e2 : w y ^ (n * k) = w (algebraMap E F (b ^ n)) := by
    rw [map_pow, map_pow, ← hy, map_pow, mul_comm n k, pow_mul]
  have w694113 : t ^ (n * k) = u (a ^ k) := by
    rw [map_pow, ← ht, pow_mul]
  have w033666 : s ^ (n * k) = u (b ^ n) := by
    rw [map_pow, ← hs, mul_comm n k, pow_mul]
  rw [← pow_le_pow_iff_left₀ (zero_le' : 0 ≤ w x) zero_le' hnk,
    ← pow_le_pow_iff_left₀ (by positivity : (0 : ℝ≥0) ≤ t) (by positivity : (0 : ℝ≥0) ≤ s) hnk, e1, e2, w694113, w033666, hequiv]

public theorem w227792 [Algebra.IsAlgebraic E F] (u : Valuation E ℝ≥0)
    (O : ValuationSubring F) (hO : ∀ a : E, algebraMap E F a ∈ O ↔ u a ≤ 1) :
    ∃ v : Valuation F ℝ≥0, ∀ x, v (algebraMap E F x) = u x := by
  set w := O.valuation
  have hE : u.IsEquiv (w.comap (algebraMap E F)) := Valuation.isEquiv_of_val_le_one fun a => by
    rw [Valuation.comap_apply, O.valuation_le_one_iff, hO a]
  have hequiv : ∀ a b : E, w (algebraMap E F a) ≤ w (algebraMap E F b) ↔ u a ≤ u b := fun a b =>
    (hE a b).symm
  have hrep : ∀ x : F, ∃ n : ℕ, n ≠ 0 ∧ ∃ a : E, w (x ^ n) = w (algebraMap E F a) :=
    fun x => v560693 w (Algebra.IsAlgebraic.isAlgebraic x)
  choose n hn a ha using hrep
  let t : F → ℝ≥0 := fun x => u (a x) ^ ((n x : ℝ)⁻¹)
  have ht : ∀ x, t x ^ n x = u (a x) := fun x => NNReal.rpow_inv_natCast_pow _ (hn x)
  have w107972 : ∀ {x : F} {k : ℕ} {b : E} {s : ℝ≥0}, k ≠ 0 → w (x ^ k) = w (algebraMap E F b) →
      s ^ k = u b → t x = s := by
    intro x k b s hk hx hs
    exact le_antisymm ((w290215 u w hequiv (hn x) hk (ha x) (ht x) hx hs).1 le_rfl)
      ((w290215 u w hequiv hk (hn x) hx hs (ha x) (ht x)).1 le_rfl)
  refine ⟨{ toFun := t, map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ }, fun c => ?_⟩
  · exact w107972 (k := 1) (b := 0) one_ne_zero (by simp) (by simp)
  · exact w107972 (k := 1) (b := 1) one_ne_zero (by simp) (by simp)
  · intro x y
    refine w107972 (mul_ne_zero (hn x) (hn y)) (b := a x ^ n y * a y ^ n x) ?_ ?_
    · calc w ((x * y) ^ (n x * n y)) = w (x ^ n x) ^ n y * w (y ^ n y) ^ n x := by
            rw [mul_pow, map_mul, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm (n y) (n x)]
        _ = _ := by rw [ha x, ha y, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    · rw [mul_pow, pow_mul, mul_comm (n x) (n y), pow_mul, ht x, ht y, map_mul, map_pow, map_pow]
  · intro x y
    rcases le_total (w x) (w y) with h | h
    · have h' : w (x + y) ≤ w y := (w.map_add x y).trans (max_le h le_rfl)
      exact ((w290215 u w hequiv (hn _) (hn y) (ha _) (ht _) (ha y) (ht y)).1 h').trans
        (le_max_right _ _)
    · have h' : w (x + y) ≤ w x := (w.map_add x y).trans (max_le le_rfl h)
      exact ((w290215 u w hequiv (hn _) (hn x) (ha _) (ht _) (ha x) (ht x)).1 h').trans
        (le_max_left _ _)
  · exact w107972 (k := 1) (b := c) one_ne_zero (by rw [pow_one]) (pow_one _)

end w727714

open w727714 in
public theorem w245461 : w351590 := by
  intro E F _ _ _ _ u
  obtain ⟨O, hO⟩ := w529597 (F := F) u
  exact w227792 u O hO

end w439130.w611278.Dual
