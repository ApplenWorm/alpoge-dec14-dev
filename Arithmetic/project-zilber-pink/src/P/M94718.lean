import Mathlib

set_option autoImplicit false
namespace w399838.w276988.w450164
open Finset

theorem w433224 (N : ℕ) : ∑ m ∈ range N, ((1 + m : ℝ) ^ 2)⁻¹ ≤ 2 - 2 / (N + 1) := by
  induction N with
  | zero => simp
  | succ N h =>
    have : ((1 + N : ℝ) ^ 2)⁻¹ ≤ 2 / (N + 1) - 2 / (N + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [N.cast_nonneg (α := ℝ)]
    rw [sum_range_succ]; push_cast; linarith
theorem w948898 (t : Finset ℤ) : ∑ k ∈ t, ((1 + |(k : ℝ)|) ^ 2)⁻¹ ≤ 4 := by
  obtain ⟨N, h⟩ := (t.image Int.natAbs).exists_nat_subset_range
  refine (sum_le_sum_of_subset_of_nonneg (t := (range N ×ˢ univ).image fun p : ℕ × Bool => cond p.2 (p.1 : ℤ) (-p.1)) (fun k m =>
    mem_image.2 ((Int.natAbs_eq k).elim (fun e => ⟨(_, true), mem_product.2 ⟨h (mem_image_of_mem _ m), mem_univ _⟩, e.symm⟩)
      fun e => ⟨(_, false), mem_product.2 ⟨h (mem_image_of_mem _ m), mem_univ _⟩, e.symm⟩)) fun _ _ _ => by positivity).trans
    ((sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_)
  have := w433224 N
  have : (0 : ℝ) ≤ 2 / (N + 1) := by positivity
  simp only [sum_product, Fintype.sum_bool, cond, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast, sum_add_distrib]
  linarith
theorem w477620 {ι κ : Type} [Fintype κ] {f : ι → κ → ℤ} (i : Function.Injective f) (s : Finset ι) :
    ∑ γ ∈ s, ∏ k, ((1 + |(f γ k : ℝ)|) ^ 2)⁻¹ ≤ 4 ^ Fintype.card κ := by
  classical
  rw [← sum_image (f := fun x : κ → ℤ => ∏ k, ((1 + |(x k : ℝ)|) ^ 2)⁻¹) i.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun k => s.image (f · k)) (image_subset_iff.2 fun γ m =>
    Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ m) fun _ _ _ => by positivity).trans ?_
  rw [← prod_univ_sum (f := fun _ (k : ℤ) => ((1 + |(k : ℝ)|) ^ 2)⁻¹), ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => w948898 _
theorem w997105 {κ : Type} [Fintype κ] {x : κ → ℝ} {g c : ℝ} (w586492 : 0 ≤ g) (h : ∀ k, (1 + |x k|) * g ≤ c) :
    g ^ (2 * Fintype.card κ) ≤ c ^ (2 * Fintype.card κ) * ∏ k, ((1 + |x k|) ^ 2)⁻¹ := by
  rw [pow_mul, pow_mul, ← card_univ, ← prod_const, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
  rw [le_mul_inv_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (by positivity) (h k) 2

end w399838.w276988.w450164
