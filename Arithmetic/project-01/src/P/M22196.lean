module
public import P.M51105

@[expose] public section
namespace w439130.v875870.w310896

theorem w929589 {K ι : Type} [Field K] [CharZero K] {τ : ι → K} (hτ : IsTranscendenceBasis ℚ τ) (f : K) :
    ∃ g, w439130.V.w618655.w854558 g τ f := by
  classical
  have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option ι => o.elim f τ) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hQ : AlgebraicIndependent ℚ (fun o : Option ι => o.elim f τ) := h.extendScalars ℚ
    have ht := (hτ.1.option_iff_transcendental f).1 hQ
    have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range τ)) K := hτ.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic f)
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨H, hH, w152520⟩ := hnot
  refine ⟨H.totalDegree + ∑ a ∈ H.support, (H.coeff a).natAbs, H, w152520, ⟨Nat.le_add_right _ _, ?_⟩, hH⟩
  exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le

end w439130.v875870.w310896
