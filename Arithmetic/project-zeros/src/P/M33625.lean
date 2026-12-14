module

public import P.M46463

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace w920300.w317590

open w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {E : w541013 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

theorem w925982 (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : E.w317654 j = ∅) :
    E.flat a₀ (S k) τ j = 0 := by
  simp [w541013.flat, hj]

theorem w255053 (h : w727536 E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ E.w317654 j) : (E.flat a₀ (S k) τ j : ℝ) ≤ S k τ (Real.log (a₀ / μ)) := by
  have hb : BddBelow ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.w317654 j) :=
    ⟨0, by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _⟩
  have h0 : 0 ≤ sInf ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.w317654 j) :=
    Real.sInf_nonneg (by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _)
  exact (Nat.floor_le h0).trans (csInf_le hb ⟨μ, hμ, rfl⟩)

theorem w276304 (h : w727536 E a₀ S n J) {M : ℝ} (w646646 : 0 ≤ M)
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k, S k (E.w196953 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : (E.flat a₀ (S k) τ j : ℝ) ≤ M := by
  rcases (E.w317654 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · rw [w925982 k τ j hj]
    simpa using w646646
  · refine (w255053 h k τ j hμ).trans ?_
    have hnn : ∀ (i : ℕ) (k' : κ), 0 ≤ S k' (E.w196953 ^ i * τ) (Real.log (a₀ / μ) + i * Real.log E.P) :=
      fun i k' => h.nonneg _ _ _
    have h1 : S k τ (Real.log (a₀ / μ)) ≤
        ∑ k', S k' (E.w196953 ^ (0 : ℕ) * τ) (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P) := by
      have := Finset.single_le_sum (f := fun k' => S k' (E.w196953 ^ (0 : ℕ) * τ)
        (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P)) (fun k' _ => hnn 0 k') (Finset.mem_univ k)
      simpa using this
    have h2 := Finset.single_le_sum (f := fun i : ℕ => ∑ k', S k' (E.w196953 ^ i * τ)
      (Real.log (a₀ / μ) + (i : ℝ) * Real.log E.P))
      (fun i _ => Finset.sum_nonneg fun k' _ => hnn i k') (Finset.mem_range.2 (Nat.succ_pos E.w646443))
    exact h1.trans (h2.trans (hM τ _))

theorem w146585 (h : w727536 E a₀ S n J) {k k' : κ} (hk : k ≠ k') (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : E.flat a₀ (S k) τ j ≠ 0) : E.flat a₀ (S k') τ j = 0 := by
  by_contra hf'
  rcases (E.w317654 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · exact hf (w925982 k τ j hj)
  · have h1 : (1 : ℝ) ≤ S k τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf) (w255053 h k τ j hμ)
    have w860464 : (1 : ℝ) ≤ S k' τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf') (w255053 h k' τ j hμ)
    rcases h.w821279 k k' τ (Real.log (a₀ / μ)) hk with h0 | h0 <;> linarith

open Classical in
theorem w233219 (h : w727536 E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k, S k (E.w196953 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (V : (L ≃ₐ[ℚ] L) × ℕ) : (E.w454603 (fun τ j => ∑ k, E.flat a₀ (S k) τ j) V : ℝ) ≤ M := by
  have := w541013.w682321 h hM V
  unfold w541013.w454603
  push_cast
  rw [Finset.sum_comm]
  exact this

theorem w173056 {ι : Type} [DecidableEq ι] (w683382 : κ → ι) (b : ι) {M : Type*} [AddCommMonoid M]
    (g : κ → M) : ∑ k ∈ Finset.univ.filter (fun k => w683382 k = b), g k = ∑ k : {k // w683382 k = b}, g k.1 :=
  Finset.sum_subtype _ (by simp) g

end w920300.w317590
