module
public import P.M66912

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

private theorem w934740 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-w698702 v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [w698702, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem w819500 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | w698702 v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage
    FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v w573381 => ?_
  change ‖FinitePlace.embedding v x‖ ≠ 1
  rw [w934740 v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
    (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
  exact w573381

private theorem w814465 (j : F) :
    {v : HeightOneSpectrum (𝓞 F) | w475894 v j} ⊆
      {v | w698702 v j ≠ 0} ∪ {v | w698702 v (j - 1728) ≠ 0} := by
  rintro v (h | h | h)
  · exact Or.inl (ne_of_lt h)
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)
theorem w720813 (M p : ℕ) (j : F) : (w498787 M p j).Finite := by
  refine ((w819500 j).union (w819500 (j - 1728))).subset ?_
  rintro v ⟨-, h | h | h⟩
  · exact Or.inl (ne_of_lt (neg_pos.mp h.1))
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)

theorem w133570 (M p : ℕ) (j : F) :
    w627568 M p j = (∑ᶠ v ∈ w498787 M p j, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

theorem w424275 (M p : ℕ) (j₁ j₂ : F) : (w215426 M p j₁ j₂).Finite := by
  refine (((w819500 j₁).union (w819500 (j₁ - 1728))).union
    ((w819500 j₂).union (w819500 (j₂ - 1728)))).subset ?_
  rintro v ⟨-, -, -, h | h⟩
  · exact Or.inl (w814465 j₁ h)
  · exact Or.inr (w814465 j₂ h)

theorem w443472 (M p : ℕ) (j₁ j₂ : F) :
    w496085 M p j₁ j₂ =
      (∑ᶠ v ∈ w215426 M p j₁ j₂, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

end w387988
