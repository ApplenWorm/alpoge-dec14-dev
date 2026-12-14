module
public import P.M04735
import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.w482158
open w357961 w357961.w080701

variable {Γ Δ : Type}

open Classical in
theorem w909307 [Fintype Γ] (A : Finset Γ) :
    (𝔼 x : Γ, if x ∈ A then (1 : ℝ) else 0) = A.card / Fintype.card Γ := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  simp

open Classical in
theorem w133843 [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) (A : Finset Γ) :
    v780494 (fun o => E o ∈ A) = A.card / Fintype.card Γ := by
  rw [v724198.w445639 hE]
  convert w909307 A

open Classical in
theorem w233824 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (hE : w369767 E) (A : Set (Γ × Δ)) :
    (𝔼 c : Δ, v780494 fun o => (E o, c) ∈ A) = 𝔼 x : Γ × Δ, if x ∈ A then (1 : ℝ) else 0 := by
  have key : ∀ c : Δ, (v780494 fun o => (E o, c) ∈ A) = 𝔼 g : Γ, if (g, c) ∈ A then (1 : ℝ) else 0 := fun c => by
    convert v724198.w445639 hE (fun g => (g, c) ∈ A)
  simp_rw [key]
  rw [Finset.expect_comm, ← Finset.univ_product_univ, Finset.expect_product]

open Classical in
theorem w671977 [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ]
    {V : w131897 → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (w451795 : ∀ A : Finset (Γ × Δ), v780494 (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : w131897 → Γ} (w943045 : w369767 Ê) (h₀ : v780494 (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : w131897 → Δ, w369767 (v908891 Ê Z) ∧ v780494 (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ := by
  have hV2 : Loc fun o => (V o).2 := v724198.w863886 hV hV (fun a _ => a.2)
  obtain ⟨Z, w512847, hi, w713276⟩ := v724198.w642039 (Z := Ê) (V := fun o => (V o).2) w943045.1 hV2
    (τ := τ + τ₀) (by
      intro A
      have h1 : v780494 (fun o => (Ê o, (V o).2) ∈ A) ≤ v780494 (fun o => V o ∈ A) +
          v780494 (fun o => (Ê o, (V o).2) ≠ V o) := v724198.w227341 (fun o => (Ê o, (V o).2)) V (· ∈ A)
      have h2 : (v780494 fun o => (Ê o, (V o).2) ≠ V o) = v780494 fun o => Ê o ≠ (V o).1 :=
        v724198.w262259 fun o => by simp [Prod.ext_iff]
      have h3 : (v780494 fun o => V o ∈ A) ≤ A.toFinset.card / Fintype.card (Γ × Δ) + τ := by
        have := w451795 A.toFinset
        simpa using this
      have h4 : (𝔼 c : Δ, v780494 fun o => (Ê o, c) ∈ A) = A.toFinset.card / Fintype.card (Γ × Δ) := by
        rw [w233824 w943045 A, ← w909307 A.toFinset]
        refine Finset.expect_congr rfl fun x _ => ?_
        simp [Set.mem_toFinset]
      linarith)
  exact ⟨Z, w250976.2 ⟨w943045, w512847, hi.symm⟩, w713276⟩

open Classical in
theorem w857835 {α : Type} [Fintype α] [Fintype Γ] {T : w131897 → α} (hT : w369767 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    v780494 (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + v780494 (fun o => T o ∉ G) := by
  set S : Finset α := Finset.univ.filter fun a => φ a ∈ A ∧ a ∈ G with hS
  have h1 : v780494 (fun o => φ (T o) ∈ A) ≤ v780494 (fun o => T o ∈ S) + v780494 (fun o => T o ∉ G) :=
    v724198.w268309 fun o hB hC hA => hB (by simp [hS, hA, not_not.1 hC])
  have h2 : v780494 (fun o => T o ∈ S) = S.card / Fintype.card α := w133843 hT S
  have h3 : S.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha ⊢
      exact ha.1
    · intro a ha b hb e
      simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hφ ha.2 hb.2 e
  have h4 : (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card Γ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
    · have hA : A.card = 0 := by
        have := A.card_le_univ
        omega
      have hS0 : S.card = 0 := by omega
      simp [hS0, hA]
    · calc (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card α :=
            div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
        _ ≤ A.card / Fintype.card Γ :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by exact_mod_cast hc)
  linarith

end w883580.w482158
