module

public import P.M47483

@[expose] public section

open scoped BigOperators
namespace w357961.w080701.w936444
open Finset

variable {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]

theorem w839927 (f : (α → ι) → ℝ) (v : α) :
    (𝔼 σ, 𝔼 i, f (Function.update σ v i)) = 𝔼 σ, f σ := by
  let e : (α → ι) × ι ≃ (α → ι) × ι := Function.Involutive.toPerm
    (fun p => (Function.update p.1 v p.2, p.1 v)) fun p => by simp
  have swap := Fintype.expect_equiv e (fun p => f (Function.update p.1 v p.2)) (fun p => f p.1) fun p => rfl
  rw [← univ_product_univ, expect_product, expect_product] at swap
  simpa using swap

theorem w351378 (g : ι → ℝ) (v : α) : (𝔼 σ : α → ι, g (σ v)) = 𝔼 i, g i := by
  rw [← w839927 (fun σ => g (σ v)) v]
  simp

variable {K : Type} {ν : ι → K} {π : ℝ}

open Classical in
theorem w856655 (hν : v234420 ν π) (c : K) : (𝔼 i, if ν i = c then (1 : ℝ) else 0) ≤ π := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ pos]
  exact hν c

theorem w501337 (hν : v234420 ν π) : 0 ≤ π := by
  classical
  exact (expect_nonneg fun i _ => by positivity).trans (w856655 hν (ν (Classical.arbitrary ι)))

open Classical in
theorem w616352 (hν : v234420 ν π) {v w : α} (h : w ≠ v) :
    (𝔼 σ : α → ι, if ν (σ v) = ν (σ w) then (1 : ℝ) else 0) ≤ π := by
  rw [← w839927 _ v]
  refine expect_le univ_nonempty fun σ _ => ?_
  simpa [Function.update_of_ne h] using w856655 hν (ν (σ w))

open Classical in
theorem w415260 (hν : v234420 ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤ k ^ 2 / 2 * π := by
  have point : ∀ σ : Fin k → ι, (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤
      (∑ p ∈ (univ : Finset (Fin k)).offDiag, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) / 2 := fun σ => by
    split_ifs with h
    · exact div_nonneg (sum_nonneg fun _ _ => by positivity) zero_le_two
    · obtain ⟨v, w, hvw, ne⟩ := Function.not_injective_iff.1 h
      have sub : ({(v, w), (w, v)} : Finset (Fin k × Fin k)) ⊆ univ.offDiag := by
        simp [insert_subset_iff, ne, ne.symm]
      have := sum_le_sum_of_subset_of_nonneg (f := fun p => if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) sub
        fun _ _ _ => by positivity
      rw [sum_pair (by simp [ne]), ite_eq_left (by exact hvw), ite_eq_left (by exact hvw.symm)] at this
      linarith
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [← expect_div, expect_sum_comm]
  have w140197 := sum_le_card_nsmul (univ : Finset (Fin k)).offDiag
    (fun p => 𝔼 σ : Fin k → ι, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) π
    fun p hp => w616352 hν (mem_offDiag.1 hp).2.2.symm
  have card : (((univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) ≤ k ^ 2 := by
    rw [offDiag_card, card_fin, sq]
    exact_mod_cast Nat.sub_le _ _
  rw [nsmul_eq_mul] at w140197
  have := mul_le_mul_of_nonneg_right card (w501337 hν)
  linarith

end w357961.w080701.w936444
