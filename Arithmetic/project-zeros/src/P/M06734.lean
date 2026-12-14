module

public import P.M79877

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w017958.w158522

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w349383 {G ι : Type} [Fintype G] [Fintype ι] (K F : ℕ) (f : ι → G → ℕ → ℕ) (J : ℝ)
    (hF : ∀ a τ j, f a τ j ≤ F) (hdisj : ∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0)
    (w513829 : ∀ a τ j, f a τ j ≠ 0 → (j : ℝ) + 1 ≤ J) (w632629 : 0 ≤ J) :
    ∑ a, ∑ τ, ∑ j ∈ Finset.range K, Real.sqrt (f a τ j) ≤ Fintype.card G * J * Real.sqrt F := by
  have w810971 : (((Finset.range K).filter fun j : ℕ => (j : ℝ) + 1 ≤ J).card : ℝ) ≤ J := by
    have hsub : ((Finset.range K).filter fun j : ℕ => (j : ℝ) + 1 ≤ J) ⊆ Finset.range ⌊J⌋₊ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ J := by push_cast; exact hj.2
      have h2 := Nat.le_floor h1
      omega
    calc (((Finset.range K).filter fun j : ℕ => (j : ℝ) + 1 ≤ J).card : ℝ) ≤ (⌊J⌋₊ : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range _).le
      _ ≤ J := Nat.floor_le w632629
  have w167635 : ∀ τ j, ∑ a, Real.sqrt (f a τ j) ≤ if (j : ℝ) + 1 ≤ J then Real.sqrt F else 0 := by
    intro τ j
    by_cases h : ∃ a, f a τ j ≠ 0
    · obtain ⟨a₀, ha₀⟩ := h
      have w579418 : ∀ b, b ≠ a₀ → f b τ j = 0 := by
        intro b hb
        rcases hdisj a₀ b (Ne.symm hb) τ j with h' | h'
        · exact absurd h' ha₀
        · exact h'
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [w579418 b hb]; simp)
        (fun h' => absurd (Finset.mem_univ a₀) h'), if_pos (w513829 a₀ τ j ha₀)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hF a₀ τ j)
    · push_neg at h
      have h0 : ∑ a, Real.sqrt (f a τ j) = 0 := by simp [h]
      rw [h0]
      split_ifs
      · exact Real.sqrt_nonneg _
      · exact le_rfl
  calc ∑ a, ∑ τ, ∑ j ∈ Finset.range K, Real.sqrt (f a τ j)
      = ∑ τ, ∑ j ∈ Finset.range K, ∑ a, Real.sqrt (f a τ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ τ : G, ∑ j ∈ Finset.range K, (if (j : ℝ) + 1 ≤ J then Real.sqrt F else 0) :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => w167635 τ j
    _ = ∑ τ : G, (((Finset.range K).filter fun j : ℕ => (j : ℝ) + 1 ≤ J).card : ℝ) * Real.sqrt F := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ τ : G, J * Real.sqrt F :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right w810971 (Real.sqrt_nonneg _)
    _ = Fintype.card G * J * Real.sqrt F := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end w920300.w017958.w158522

end
