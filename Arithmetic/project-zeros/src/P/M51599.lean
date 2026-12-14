module

public import P.M47483

@[expose] public section

open scoped BigOperators
namespace w357961.w080701.w936444
open Finset

variable {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]

theorem w839927 (f : (α → ι) → ℝ) (v : α) :
    (𝔼 σ, 𝔼 i, f (Function.update σ v i)) = 𝔼 σ, f σ := by
  let e : (α → ι) × ι ≃ (α → ι) × ι :=
    ⟨fun p => (Function.update p.1 v p.2, p.1 v), fun p => (Function.update p.1 v p.2, p.1 v),
      fun p => by ext <;> simp, fun p => by ext <;> simp⟩
  have h := Fintype.expect_equiv e (fun p => f (Function.update p.1 v p.2)) (fun p => f p.1)
    fun _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at h
  simpa using h

theorem w351378 (g : ι → ℝ) (v : α) : (𝔼 σ : α → ι, g (σ v)) = 𝔼 i, g i := by
  simpa using (w839927 (fun σ => g (σ v)) v).symm

variable {K : Type} {ν : ι → K} {π : ℝ}

open Classical in
theorem w856655 (hν : v234420 ν π) (c : K) : (𝔼 i, if ν i = c then (1 : ℝ) else 0) ≤ π := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ (by positivity)]
  exact hν c

theorem w501337 (hν : v234420 ν π) : 0 ≤ π := by
  classical
  exact (expect_nonneg fun i _ => by split_ifs <;> norm_num).trans
    (w856655 hν (ν (Classical.arbitrary ι)))

open Classical in
theorem w616352 (hν : v234420 ν π) {v w : α} (h : w ≠ v) :
    (𝔼 σ : α → ι, if ν (σ v) = ν (σ w) then (1 : ℝ) else 0) ≤ π := by
  rw [← w839927 _ v]
  refine (expect_le_expect fun σ _ => ?_).trans (expect_const univ_nonempty π).le
  simpa [Function.update_of_ne h] using w856655 hν (ν (σ w))

open Classical in
theorem w415260 (hν : v234420 ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤ k ^ 2 / 2 * π := by
  have hs (σ : Fin k → ι) : (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤
      ∑ a, ∑ b ∈ Iio a, if ν (σ a) = ν (σ b) then 1 else 0 := by
    split_ifs with hi
    · positivity
    obtain ⟨a, b, hab, w713276⟩ : ∃ a b, ν (σ a) = ν (σ b) ∧ a ≠ b := by
      simpa [Function.Injective] using hi
    wlog hl : b < a generalizing a b
    · exact this b a hab.symm w713276.symm ((lt_or_gt_of_ne w713276).resolve_right hl)
    refine le_trans ?_ (single_le_sum (fun a _ => by positivity) (mem_univ a))
    exact le_trans (by simp [hab]) (single_le_sum (fun b _ => by positivity) (mem_Iio.2 hl))
  refine (expect_le_expect fun σ _ => hs σ).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum fun a _ => ?_).trans (b := ∑ a : Fin k, (a : ℝ) * π) ?_
  · rw [expect_sum_comm]
    exact (sum_le_sum fun b hb => w616352 hν (mem_Iio.1 hb).ne).trans (by simp)
  have hg (n : ℕ) : (∑ i ∈ range n, (i : ℝ)) * 2 = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
  nlinarith [hg k, w501337 hν]

end w357961.w080701.w936444
