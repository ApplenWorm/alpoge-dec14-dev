import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Group.Indicator

noncomputable section

open scoped ENNReal

namespace w403962.w506519

def w290720 {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a

theorem w757876 {α : Type} {A : Set α} (hA : A.Finite) :
    (A.ncard : ℝ≥0∞) = w290720 A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, w290720,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp

theorem w760812 {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ w290720 A := by
  rcases A.finite_or_infinite with hA | hA
  · exact (w757876 hA).le
  · simp [hA.ncard]

theorem w036277 {α : Type} {A B : Set α} (h : A ⊆ B) : w290720 A ≤ w290720 B :=
  ENNReal.tsum_le_tsum fun a => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) a

theorem w023111 {α : Type} (F : α → ℕ) :
    ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a, (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · simp [finsum_of_infinite_support h]

theorem w079300 (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn

private theorem w799970 (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv]
    omega
  simp only [key]
  rw [ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp [tsum_fintype]

theorem w531193 (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [w799970 (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), w079300,
    ENNReal.one_sub_inv_two, inv_inv]
  ring

theorem w554269 : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    split_ifs at hab <;> omega
  have w157548 : ∀ n, φ n / 4 = n.natAbs / 2 := fun n => by
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)
        = ∑' n : ℤ, (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by simp only [w157548]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) :=
        ENNReal.tsum_comp_le_tsum_of_injective hφ fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)
    _ = 8 := by simpa using w531193 0

theorem w560068 (g : ℤ → ℝ≥0∞) (s : ℕ) :
    ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq,
      ENNReal.tsum_prod (f := fun a b => ∏ i, g ((Fin.consEquiv fun _ => ℤ) (a, b) i))]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right, ih, pow_succ']

theorem w907934 {a s : ℕ} (ha : 0 < a) (hs : 0 < s) (y : ℕ) :
    y ^ s ≤ (a * s) ^ s * 2 ^ (y / a) := by
  have w578897 : y ≤ a * s * 2 ^ (y / (a * s)) :=
    (Nat.lt_mul_div_succ y (Nat.mul_pos ha hs)).le.trans (by gcongr; exact Nat.lt_two_pow_self)
  have w053627 : y / (a * s) * s ≤ y / a := by
    rw [Nat.le_div_iff_mul_le ha, mul_assoc, mul_comm s]
    exact Nat.div_mul_le_self y (a * s)
  calc y ^ s ≤ (a * s * 2 ^ (y / (a * s))) ^ s := Nat.pow_le_pow_left w578897 s
    _ = (a * s) ^ s * 2 ^ (y / (a * s) * s) := by rw [mul_pow, ← pow_mul]
    _ ≤ (a * s) ^ s * 2 ^ (y / a) := by gcongr

private theorem w708091 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

private theorem w596321 (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t),
    w708091, one_mul]

theorem w939882 {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [w596321 a k j, w596321 b j k, add_comm k j]
  gcongr

theorem w087790 {a b k j : ℕ}
    (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) : a * 2 ^ j ≤ b * 2 ^ k := by
  rw [w596321 a k j, w596321 b j k, add_comm k j] at h
  have h2 := mul_le_mul_left h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, w708091, mul_one, mul_one] at h2
  exact_mod_cast h2

theorem w812810 {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, w708091, one_mul]
    _ ≤ c * 2⁻¹ ^ k := by rw [mul_comm c]; gcongr

theorem w935563 {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (w307765 : Q ≠ 0) (w717004 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞))
    (hab : a < b) : ∃ w, L w < R w := by
  by_contra! h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w => by gcongr; exact h w).trans hL)
  exact hab.not_ge ((ENNReal.mul_le_mul_iff_left w307765 w717004).1 h1)

theorem w119004 {x β γ : ℝ≥0∞} {n₀ : ℕ} {B C : ℕ → ℕ}
    (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β) (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) :
    ∑' w, x ^ w * ((n₀ * (B w + C w) : ℕ) : ℝ≥0∞) ≤ n₀ * (β + γ) := by
  calc ∑' w, x ^ w * ((n₀ * (B w + C w) : ℕ) : ℝ≥0∞)
        = n₀ * (∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ n₀ * (β + γ) := by gcongr

theorem w377392 {α : Type} {x β : ℝ≥0∞} (S : ℕ → Set α) (hfin : ∀ w, (S w).Finite)
    (T s : ℕ) (hS : β ≤ ∑' w, x ^ w * w290720 (S w)) :
    ((T ^ s : ℕ) : ℝ≥0∞) * β ≤ ∑' w, x ^ w * (((S w).ncard * (T + 1) ^ s : ℕ) : ℝ≥0∞) := by
  calc ((T ^ s : ℕ) : ℝ≥0∞) * β ≤ ((T ^ s : ℕ) : ℝ≥0∞) * ∑' w, x ^ w * w290720 (S w) := by gcongr
    _ = ∑' w, x ^ w * (w290720 (S w) * ((T ^ s : ℕ) : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun w => by ring
    _ ≤ ∑' w, x ^ w * (((S w).ncard * (T + 1) ^ s : ℕ) : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, w757876 (hfin w)]
        gcongr
        exact Nat.le_succ T

private theorem w538450 (s : ℕ) : s * 5 ^ s ≤ 5 * 6 ^ s := by
  induction s with
  | zero => norm_num
  | succ k ih =>
    have h5 : 5 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_succ, pow_succ]
    nlinarith

private theorem w726331 (s : ℕ) :
    2 * (112 * s + 4 * s * 8 ^ s) * 208 ^ s ≤ 100 * 2000 ^ s := by
  have ha : 224 * s * 208 ^ s ≤ 50 * 2000 ^ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    have h1 : 1 + k ≤ 2 ^ (1 + k) := Nat.lt_two_pow_self.le
    have h2 : 416 ^ k ≤ 2000 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc 224 * (1 + k) * 208 ^ (1 + k) ≤ 224 * 2 ^ (1 + k) * 208 ^ (1 + k) := by gcongr
      _ = 224 * 416 * 416 ^ k := by rw [mul_assoc, ← mul_pow, pow_add]; ring
      _ ≤ 50 * 2000 ^ (1 + k) := by rw [pow_add, pow_one]; omega
  have hb : 8 * s * 8 ^ s * 208 ^ s ≤ 50 * 2000 ^ s := by
    have h1 : s * 1664 ^ s * 5 ^ s ≤ 5 * 2000 ^ s * 5 ^ s :=
      calc s * 1664 ^ s * 5 ^ s = s * 5 ^ s * 1664 ^ s := by ring
        _ ≤ 5 * 6 ^ s * 1664 ^ s := Nat.mul_le_mul_right _ (w538450 s)
        _ = 5 * 9984 ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 5 * 10000 ^ s := by gcongr; norm_num
        _ = 5 * 2000 ^ s * 5 ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
    have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity)
    calc 8 * s * 8 ^ s * 208 ^ s = 8 * (s * 1664 ^ s) := by
          rw [show (1664 : ℕ) = 8 * 208 by norm_num, mul_pow]; ring
      _ ≤ 50 * 2000 ^ s := by omega
  nlinarith

theorem w268494 {s g n₀ c' : ℕ} (hs : 0 < s) (hg : 0 < g) (hn₀ : 0 < n₀)
    (hc' : 100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c') :
    n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) * 2 < 2 ^ c' ∧
      14 * s ≤ 2 ^ (2 * c') := by
  refine ⟨?_, ?_⟩
  · rw [mul_assoc 2000, mul_pow] at hc'
    calc n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) * 2
          = n₀ * (g * s ^ 3) ^ s * (2 * (112 * s + 4 * s * 8 ^ s) * 208 ^ s) := by
          rw [mul_assoc 208, mul_pow]; ring
      _ ≤ n₀ * (g * s ^ 3) ^ s * (100 * 2000 ^ s) := Nat.mul_le_mul_left _ (w726331 s)
      _ = 100 * n₀ * (2000 ^ s * (g * s ^ 3) ^ s) := by ring
      _ < 2 ^ c' := hc'
  · have h2 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
    calc 14 * s ≤ 2000 * g * s ^ 3 := by nlinarith
      _ ≤ (2000 * g * s ^ 3) ^ s := Nat.le_self_pow hs.ne' _
      _ ≤ 100 * n₀ * (2000 * g * s ^ 3) ^ s := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ c' := hc'.le
      _ ≤ 2 ^ (2 * c') := Nat.pow_le_pow_right two_pos (by omega)

end w403962.w506519
