import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

theorem w276651 : w052449 := by
  intro E P _ _ v r a ⟨Q₁, hQ₁⟩
  have : Nonempty (Fin r → P) := ⟨Q₁⟩
  let f : (Fin r → P) → ℝ := fun Q => v (Matrix.of fun i j => a i (Q j)).det
  obtain ⟨Q₀, w686030⟩ := Finite.exists_max f
  let M : Matrix (Fin r) (Fin r) E := Matrix.of fun i j => a i (Q₀ j)
  have hpos : 0 < v M.det := lt_of_lt_of_le (v.pos hQ₁) (w686030 Q₁)
  have w557112 : M.det ≠ 0 := v.pos_iff.mp hpos
  have hsup : (⨆ Q : Fin r → P, f Q) = v M.det :=
    le_antisymm (ciSup_le w686030) (le_ciSup (Set.finite_range f).bddAbove Q₀)
  refine ⟨M⁻¹, ?_, ?_⟩
  · change v M⁻¹.det * (⨆ Q : Fin r → P, f Q) = 1
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, hsup]
    exact inv_mul_cancel₀ hpos.ne'
  · intro i y
    have key : ∑ j, M⁻¹ i j * a j y = (M⁻¹.mulVec fun j => a j y) i := rfl
    have hcol : M.updateCol i (fun j => a j y) =
        Matrix.of fun j k => a j (Function.update Q₀ i y k) := by
      ext j k
      by_cases h : k = i
      · subst h; simp
      · simp [h, M]
    rw [key, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
      Pi.smul_apply, Matrix.cramer_apply, hcol, smul_eq_mul, map_mul, Ring.inverse_eq_inv',
      map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact w686030 (Function.update Q₀ i y)

end w439130.w893729.w303889
