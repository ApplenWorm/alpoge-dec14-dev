module

public import P.M26907
public import P.M95856
public import P.M82159

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w117123

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v718188 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      (∀ (p : R.supp) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
          R.S k ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (w231743.w246276 : ℝ) / 2) ∧
      (∀ (p : R.supp), (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
          R.S k ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ w231743.sc.n) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ⟨Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))), ?_⟩⟩
  intro w231743 R hx
  exact ⟨fun p b τ u => w053390.w368359 R hx p b τ u,
    fun p hp b τ u => w053390.w735413 R hx p hp b τ u⟩

end w920300.w117123
