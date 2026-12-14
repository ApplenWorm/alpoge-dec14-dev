module
public import P.M39842

@[expose] public section

noncomputable section
namespace w439130.V.w121505

namespace w744093

variable {K : Type} [Field K] [CharZero K]

theorem w366598 (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem w268920 {ι : Type} (s : Finset ι) (g : ι → K) (D : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, g i • D i) x = ∑ i ∈ s, g i * D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

end w744093

open w744093 in
theorem w365581 : w744093 := by
  intro w251088 F _ 𝒢 d
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ 𝒢.K) 𝒢.T :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis
  refine sub_eq_zero.1 (w251088 𝒢.K ⊥ 𝒢.K (Fin 𝒢.s) 𝒢.T hbot _ (fun x hx => ?_) (fun j => ?_))
  · rw [Derivation.sub_apply, w268920, w366598 d hx]
    simp [w366598 _ hx]
  · rw [Derivation.sub_apply, w268920]
    simp [𝒢.dual]

end w439130.V.w121505
