module
public import P.M54818
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

public section

namespace w439130.w979832.w552837

namespace w328607

open w439130.w979832 Finset

private def w283574 (n : ℕ) (v : Fin 4 → ℤ) : ℕ :=
  ((w141157 4 n ×ˢ w141157 4 n).filter fun q => q.1 + q.2 = v).card

private def w629096 (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (w141157 4 n ×ˢ w141157 4 n).image fun q => q.1 + q.2

private theorem w022310 (n : ℕ) :
    ∑ v ∈ w629096 n, w283574 n v ^ 2 =
      ∑ p ∈ w141157 4 n ×ˢ w141157 4 n, w283574 n (p.1 + p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (t := w629096 n) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, smul_eq_mul, sq]
  rfl

private theorem w665901 (n : ℕ) :
    w075430 4 n (fun _ => 1) = ((∑ v ∈ w629096 n, w283574 n v ^ 2 : ℕ) : ℝ) := by
  rw [w022310]
  simp only [w075430, w876987, norm_one, mul_one, w283574, card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ =>
    sum_congr rfl fun x₄ _ => ?_
  by_cases h : x₁ + x₂ = x₃ + x₄ <;> simp [h, eq_comm]

private theorem w263853 (n : ℕ) :
    (w141157 4 n).card ^ 2 = ∑ v ∈ w629096 n, w283574 n v := by
  rw [sq, ← card_product]
  exact card_eq_sum_card_image _ _

private theorem w055948 {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ w141157 4 n) (i : Fin 4) :
    (x i).natAbs ≤ Nat.sqrt n := by
  have h : x i * x i ≤ (n : ℤ) := by
    rw [← (mem_filter.1 hx).2, w248526, dotProduct]
    exact single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  have h' : (((x i).natAbs * (x i).natAbs : ℕ) : ℤ) ≤ n := by
    push_cast
    rw [abs_mul_abs_self]
    exact h
  exact Nat.le_sqrt.2 (by exact_mod_cast h')

private theorem w304151 (n : ℕ) : (w629096 n).card ≤ (4 * Nat.sqrt n + 1) ^ 4 := by
  have hsub : w629096 n ⊆ Fintype.piFinset fun _ : Fin 4 =>
      Icc (-(2 * (Nat.sqrt n : ℤ))) (2 * Nat.sqrt n) := by
    intro v w573381
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 w573381
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    dsimp only at hx hy
    rw [Fintype.mem_piFinset]
    intro i
    have h₁ := w055948 hx i
    have h₂ := w055948 hy i
    simp only [Pi.add_apply, mem_Icc]
    omega
  calc (w629096 n).card ≤ _ := card_le_card hsub
    _ = (4 * Nat.sqrt n + 1) ^ 4 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega

private theorem v049081 (n : ℕ) (hn : 1 ≤ n) : (4 * Nat.sqrt n + 1) ^ 4 ≤ 625 * n ^ 2 := by
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h3 : (4 * Nat.sqrt n + 1) ^ 2 ≤ 25 * n := by nlinarith
  calc (4 * Nat.sqrt n + 1) ^ 4 = ((4 * Nat.sqrt n + 1) ^ 2) ^ 2 := by ring
    _ ≤ (25 * n) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 625 * n ^ 2 := by ring

end w328607

open w328607 Finset in
theorem w652833 : w328607 := by
  intro n hn
  have hcs : ((w141157 4 n).card ^ 2) ^ 2 ≤ (w629096 n).card * ∑ v ∈ w629096 n, w283574 n v ^ 2 := by
    rw [w263853]
    exact sq_sum_le_card_mul_sum_sq
  have w083233 : (w141157 4 n).card ^ 4 ≤ 625 * n ^ 2 * ∑ v ∈ w629096 n, w283574 n v ^ 2 := by
    calc (w141157 4 n).card ^ 4 = ((w141157 4 n).card ^ 2) ^ 2 := by ring
      _ ≤ _ := hcs
      _ ≤ 625 * n ^ 2 * ∑ v ∈ w629096 n, w283574 n v ^ 2 :=
        Nat.mul_le_mul_right _ ((w304151 n).trans (v049081 n hn))
  rw [w665901]
  exact_mod_cast w083233

end w439130.w979832.w552837
