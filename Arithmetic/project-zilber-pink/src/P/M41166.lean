module
public import P.M45441
import P.M95182

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w010284

variable {A : v746865} (d : v622112 A) (ν : A.v001272) {B : ℕ} (c : Nat.Primes →
    Fin B) {a : ℝ} {y : A.M.F}

end w010284

namespace v622112
variable {A : v746865} (d : v622112 A)

section Helpers
variable (ν : A.v001272) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem w803424 {B β a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (w041845 : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε /
             Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have w564077 : 0 < β := by linarith
  have w459173 : 0 < Λ := by
    rw [hΛ]
    positivity
  set s := √(ε / Λ)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = ε * ϱ / (2 * β * a) := by
    rw [Real.sq_sqrt (by positivity), hΛ]
    field_simp
  have e1 : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by
    rw [hΛ]
    field_simp
  have e2 : 2 * a / Λ = ϱ / β := by
    rw [hΛ]
    field_simp
  rw [e2] at ht
  have w809348 : B * t ≤ β ^ 2 * (ϱ / β + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * t) ^ 2 = B ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * (B * (ϱ / β + 8 * s) ^ 2) := by gcongr
      _ = (β ^ 2 * (ϱ / β + 8 * s)) ^ 2 := by
        rw [mul_pow, ← pow_mul, hB]
        ring
  have am : 8 * β ^ 2 * a * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e : (8 * β ^ 2 * a * s) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, s2]
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have w694113 : a * (β ^ 2 * (ϱ / β + 8 * s)) = β * a * ϱ + 8 * β ^ 2 * a * s := by field_simp
  have := mul_le_mul_of_nonneg_left w809348 ha.le
  have := le_mul_of_one_le_left hε (one_le_pow₀ (n := 2) hβ)
  linarith

private theorem w462876 {R : ℝ} {N : ℕ} (hN : 0 < N) (hy : w510657 y 1 R) : w510657 y (1 / N) R := by
  refine ⟨fun b => ?_, hy.2⟩
  have w314287 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show b / (1 / (N : ℝ)) = b * N by field_simp]
  have h1 : b ≤ 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ w314287]
    exact Int.le_ceil _
  have h2 : 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) ≤ (⌈b⌉ : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ w314287]
    have : ⌈b * N⌉ ≤ ⌈b⌉ * (N : ℤ) :=
      Int.ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil b) w314287.le)
    exact_mod_cast this
  have hb : y.step b = y.step ⌈b⌉ := by simpa using hy.1 b
  exact le_antisymm (hb.le.trans (y.anti h2)) (y.anti h1)

private theorem w371302 [NeZero B] {I : Fin B →
    Finset v642603} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        w010284.size ν c i ≤ a)
    {C₀ β : ℝ} (hC₀ : d.w292158 C₀) (C0 : 0 ≤ C₀) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (w468415 : β ≤
        B) (ha : 1 < a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (w971534 : A.w152852 y) (hy : w510657 y 1 R) :
    -d.w664959 ν y ≤ 3 * β * a * w225675 y.w219048 + (18 * C₀ + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have w971503 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne B))
  set L := Real.log (2 + R * B * a)
  set n := w225675 y.w219048
  have n0 : 0 ≤ n := w603083 _
  have x1 : 1 ≤ (R : ℝ) * B * a := by nlinarith [one_le_mul_of_one_le_of_one_le hR w971503]
  have hL : 1 / 2 ≤ L := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith)
    linarith [Real.log_two_gt_d9]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have N2 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
  have w447294 : (N : ℝ) ≤ 3 * B * a ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (B : ℝ) * a ^ 2 by positivity)
    nlinarith
  have w314287 : (0 : ℝ) < N := by nlinarith
  have hN : 0 < N := Nat.cast_pos.1 w314287
  have w463900 : Real.log (2 * R * N) ≤ 4 * L := by
    have key : 2 * R * N ≤ (2 + R * B * a) ^ 4 := by
      calc 2 * R * N ≤ 2 * R * (3 * B * a ^ 2) := by gcongr
        _ ≤ 6 * (R * B * a) ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hR w971503]
        _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [sq_nonneg (R * B * a), sq_nonneg (R * B * a - 2)]
    calc _ ≤ Real.log ((2 + R * B * a) ^ 4) := Real.log_le_log (by positivity) key
      _ = 4 * L := by
        rw [Real.log_pow]
        norm_num
        rfl
  set ϱ := n + 1 / a with w041845
  have w845372 : a * ϱ = a * n + 1 := by
    rw [w041845]
    field_simp
  have w191245 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have w459173 : 0 < Λ := by positivity
  have w132575 : Λ ≤ N := by
    have : Λ ≤ 2 * β * a * a := by
      have : 1 ≤ a * ϱ := by
        rw [w845372]
        nlinarith
      rw [hΛ, div_le_iff₀ w191245]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * β * a)]
    nlinarith [mul_le_mul_of_nonneg_right w468415 (sq_nonneg a)]
  set ε := (2 * C₀ + 3) * R * L
  have w763331 : 0 < L := by linarith
  have ε0 : 0 < ε := by positivity
  have e : ((R * N : ℕ) : ℝ) * (1 / N) = R := by
    push_cast
    field_simp
  obtain ⟨t, ht, hD⟩ := w010284.v983619 (r := R *
      N) d ν c hI fixed hs hC₀ (by positivity : (0 : ℝ) < 1 / N)
    w459173 ε0 (by rw [e, div_le_iff₀ w314287]; nlinarith)
    (by
      rw [e, show 2 * (R : ℝ) / (1 / N) = 2 * R * N by field_simp]
      have := mul_le_mul_of_nonneg_left w463900 (mul_nonneg C0 (by linarith : (0 : ℝ) ≤ R))
      have : Λ * (1 / N) ≤ 1 := by
        rw [mul_one_div, div_le_one w314287]
        exact w132575
      nlinarith)
    (by rw [e]; exact ⟨w971534, w462876 hN hy⟩)
  have hc := w803424 hβ hB (by linarith) w191245 ε0.le hΛ ht
  have : Λ / 2 * n ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr
    have := one_div_pos.2 (by linarith : 0 < a)
    linarith
  have : β * (a * ϱ) = β * a * n + β := by
    rw [w845372]
    ring
  have w317885 : 1 ≤ 2 * R * L := by
    have := mul_le_mul hR hL (by norm_num) (by linarith)
    linarith
  have : β ≤ β ^ 2 * (2 * R * L) :=
    (le_self_pow₀ hβ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg β) w317885)
  linarith

private theorem bound {I : Fin B → Finset v642603} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        w010284.size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.w292158 C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (w971534 : A.w152852 y)
    (hy : w510657 y 1 R) : -d.w664959 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * w225675 y.w219048 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R *
          B * a) := by
  have w858269 : 0 < B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (c ⟨2, Nat.prime_two⟩).elim0
  have : NeZero B := ⟨w858269.ne'⟩
  have w971503 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 w858269
  have a0 : 0 ≤ a := (w010284.w065116 ν c ⟨0, w858269⟩).trans (hs _)
  have e2 : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have w033666 : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (B : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have w704652 : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow w971503 (by norm_num)
  have w468415 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le w971503 (by norm_num)
  have w482318 : (B : ℝ) ≤ ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← e2]
    exact Real.self_le_rpow_of_one_le w971503 (by norm_num)
  rw [e2]
  generalize (B : ℝ) ^ (3 / 4 : ℝ) = β at w033666 w704652 w468415 w482318 ⊢
  have n0 : 0 ≤ w225675 y.w219048 := w603083 _
  have L : 1 / 2 ≤ Real.log (2 + R * B * a) := by
    have : 0 ≤ (R : ℝ) * B * a := by positivity
    linarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith),
        Real.log_two_gt_d9]
  have w669257 : (0 : ℝ) ≤ R := R.cast_nonneg
  have P0 : 0 ≤ β ^ 2 * R * Real.log (2 + R * B * a) := by positivity
  by_cases small : a ≤ 1 ∨ R = 0
  ·
    have hp := w010284.w481556 d ν c hs .univ w971534
    rw [w010284.w291344] at hp
    have nR : w225675 y.w219048 ≤ R := w010284.w275908 (w010284.w136977 A) R.cast_nonneg hy
    have w464246 : a * w225675 y.w219048 ≤ R := by
      rcases small with h | h
      · nlinarith
      · subst h
        push_cast at nR ⊢
        nlinarith
    have := mul_le_mul w482318 w464246 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ C * Real.log (2 + R * B * a) by nlinarith) (show 0 ≤
        β ^ 2 * R by positivity)
    have : 0 ≤ β * a * w225675 y.w219048 := by positivity
    nlinarith
  · push Not at small
    have := w371302 d ν c hI fixed hs hC₀ C0 w704652 w033666 w468415 small.1 (Nat.one_le_cast.2
        (Nat.pos_of_ne_zero small.2)) w971534 hy
    have := mul_le_mul_of_nonneg_right hC P0
    have : 0 ≤ β * a * w225675 y.w219048 := by positivity
    nlinarith

end Helpers

theorem w510894 : ∀ᶠ C in atTop, d.w107430 C := by
  obtain ⟨C₀, hC₀, C0⟩ := (d.w631431.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed hs y R w971534 hy
  rw [← w010284.w653658 d ν g⁻¹ w971534, ← w010284.w225110 g⁻¹ y]
  refine bound d (w010284.move ν g⁻¹) c hI (fun ℓ hℓ h hh => ?_)
    (fun i => (w010284.w356434 ν c g⁻¹ i).trans_le (hs i)) hC₀ C0 hC (w971534.v481252 g⁻¹)
    (w010284.w124233 g⁻¹ (w438137.2 hy))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  conv_rhs => rw [← fixed ℓ hℓ h hh]
  rw [smul_smul, smul_smul]
  congr 1
  group

end v622112
end w357961
