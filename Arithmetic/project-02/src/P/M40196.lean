import P.M87277

noncomputable section

namespace w439130.w902588.Height

open Module
open scoped NNReal

namespace w077122

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem w826900 {ν : w267866 L t → V → ℝ≥0} {W : Submodule Ω V} (h : w092911 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, he, -⟩ := h
  subst he
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem w390442 (hA : w900823) (hB : v696127 L t) (ν : w267866 L t → V → ℝ≥0) :
    w180682 ν (⊥ : Submodule Ω V) = 0 := by
  have w573381 : ∀ b : w267866 L t, w553964 (w907786 Ω (ν b) (v929462 (⊥ : Submodule Ω V))) = w553964 (b.1 1) := by
    intro b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [w907786]
  simp only [w180682, w573381]
  exact ((hA.mean L Ω t hB).product 1 one_ne_zero).2

end w077122

theorem w640444 : w705270 := by
  intro hA L Ω _ _ _ t hB V _ _ ν W a hW
  have hD := hA.degree L Ω t hB V V V
  have := w077122.w826900 hW
  refine ⟨w077122.w390442 hA hB ν, fun a' ha h U hU => ?_, fun W' hW' hr h hd U hU => ?_,
    fun v w573381 w961853 U hU => ?_⟩
  · have h1 := h U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h2)]
  · have : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have hrR : (finrank Ω W : ℝ) = finrank Ω W' + 1 := by exact_mod_cast hr
    by_cases hUW : U ≤ W'
    · have h1 := h U hUW
      rw [hrR]
      linarith
    · have hsup : U ⊔ W' = W := by
        apply Submodule.eq_of_le_of_finrank_eq (sup_le hU hW')
        have hlt : W' < U ⊔ W' := lt_of_le_of_ne le_sup_right fun h => hUW (by rw [h]; exact le_sup_left)
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_mono (sup_le hU hW')
        omega
      have hsub := hD.w315646 ν U W' (by rw [hsup]; exact hW)
      rw [hsup] at hsub
      have h1 := h (U ⊓ W') inf_le_right
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W'
      rw [hsup] at hdim
      have w441543 : (finrank Ω W : ℝ) + finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω U + finrank Ω W' := by
        exact_mod_cast hdim
      have h3 : (finrank Ω W' : ℝ) - finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω W - finrank Ω U := by
        linarith
      rw [h3] at h1
      linarith
  · have hl := (hD.line ν W v hW w573381 w961853).2
    have h1 : finrank Ω (Ω ∙ v) = 1 := finrank_span_singleton w961853
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have h2 := Submodule.finrank_mono hU
    rw [h1] at h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h0 | h0
    · have w416294 : U = ⊥ := Submodule.finrank_eq_zero.1 h0
      subst w416294
      rw [h1, h0, w077122.w390442 hA hB ν, hl]
      simp
    · have w721042 : U = Ω ∙ v := Submodule.eq_of_le_of_finrank_eq hU (by rw [h0, h1])
      subst w721042
      simp

end w439130.w902588.Height
