import P.M45441
import P.M41166
import P.M95182
import P.M58553
import P.M24585

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w403962.w233010.w619976
open w357961
open w903466 v767560
namespace w010284
open w357961.w010284
private theorem w205405 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (w041845 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
             (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have w564077 : 0 < β := one_pos.trans_le hβ
  have w459173 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have w464261 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have w364845 : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem w688773 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem w368511 {K : Type} [Field K] {M : w322504.{0} K} {y : M.F}
    {R N : ℕ} (hN : 0 < N)
    (h : w904492.w327685 y R) : w510657 y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (w438137.2 h).2⟩
  have w314287 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have w118672 : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ w314287, ← Int.cast_natCast, ← Int.cast_mul,
        Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ w314287]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, w118672]

variable {A : v746865} (d : v622112 A) (ν : A.v001272) {B : ℕ} (c : Nat.Primes → Fin B)
    {a : ℝ} {y : A.M.F}

private theorem w371302 [NeZero B] {I : Fin B → Finset v642603}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.w292158 C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3)
        (w468415 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (w971534 : A.w152852 y) (hy : w904492.w327685 y R) :
    -d.w664959 ν y ≤ 3 * β * a * w225675 y.w219048 + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have w971503 : (1 : ℝ) ≤ B := hβ.trans w468415
  have w165617 := w688773 hR w971503 ha
  have w755921 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have w037374 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have w966260 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have w253539 := w603083 y.w219048
  set ϱ := w225675 y.w219048 + a⁻¹ with w041845
  have w845372 : a * ϱ = a * w225675 y.w219048 + 1 := by rw [w041845]; field_simp
  have w191245 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have w459173 : 0 < Λ := by positivity
  have w132575 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ w191245]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [w845372]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := v983619 d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) w459173 (by positivity)
                           (by rw [range]; exact (inv_le_one_of_one_le₀ w966260).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left w165617 (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left w132575 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left w755921 (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨w971534, by rw [range]; exact w368511 hN hy⟩
  have total := w205405 hβ hB (by positivity) w191245 (by positivity) hΛ ht
  have penalty : Λ / 2 * w225675 y.w219048 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have w433116 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * w225675 y.w219048 + 1) := by rw [w845372]
  linarith

private theorem w779840 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (w971534 : A.w152852 y) (hy : w904492.w327685 y R) : -d.w664959 ν y ≤ B * R := by
  have a0 : 0 ≤ a := (w065116 ν c 0).trans (size_le 0)
  have le := w481556 d ν c size_le .univ w971534
  have range := w275908 (w136977 A) R.cast_nonneg (w438137.2 hy)
  rw [w291344] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset v642603}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.w292158 C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (w971534 : A.w152852 y)
    (hy : w904492.w327685 y R) : -d.w664959 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * w225675 y.w219048 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (w065116 ν c 0).trans (size_le 0)
  have w971503 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow w971503 (by norm_num)
  have w468415 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le w971503 (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have w482318 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le w971503 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have w755921 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have w253539 := w603083 y.w219048
  have w171972 : 2 ≤ C := by linarith
  rw [two] at w482318 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.w664959 ν y ≤ B * R := w779840 d ν c size_le small w971534 hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (w371302 d ν c hI fixed size_le hC₀ C0 hβ four w468415 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) w971534 hy).trans ?_
    gcongr
    norm_num
end w010284

namespace v622112
open w357961.v622112
variable {A : v746865} (d : v622112 A)

theorem _root_.w403962.w233010.w619976.w187024 {C₀ C : ℝ} (box : d.w292158
    C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.w107430 C := by
  intro B I g ν c a hI fixed size_le y R w971534 hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← w010284.w653658 d ν g⁻¹ w971534, ← w010284.w225110 g⁻¹ y]
  refine w010284.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (w010284.w356434 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (w971534.v481252 g⁻¹) (w438137.1 (w010284.w124233 g⁻¹ (w438137.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.w403962.w233010.w619976.w957898 {C : ℝ} (hC : 18 * 96 + 33
    ≤ C) :
    d.w107430 C :=
  w403962.w233010.w619976.w187024 d (box :=
      w403962.w233010.w619976.w540784 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC

end v622112
end w403962.w233010.w619976
