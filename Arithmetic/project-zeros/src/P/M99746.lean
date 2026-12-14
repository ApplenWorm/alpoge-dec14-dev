module

public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w413812

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

theorem w285291 (hN : w231743.N = 0) : 0 ≤ w231743.D := by
  haveI : IsEmpty (Fin w231743.N) := by rw [hN]; infer_instance
  obtain ⟨y, hy, -⟩ := w231743.w978209 (fun ν => isEmptyElim ν) (by
    refine ⟨⟨∅, ?_⟩, fun c => ?_⟩
    · intro x x' _
      exact Subsingleton.elim _ _
    · simp only [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, div_one]
      have hc : ∀ ω : w131897, (fun ν : Fin w231743.N => (isEmptyElim ν : w131897 → w778835 w231743.w.D w231743.q) ω) = c :=
        fun ω => Subsingleton.elim _ _
      simp only [hc, eq_self_iff_true, v780494, Set.setOf_true]
      simp)
  exact (Ext.w488754 _ hy.fin).trans hy.ht

end w920300.w413812
