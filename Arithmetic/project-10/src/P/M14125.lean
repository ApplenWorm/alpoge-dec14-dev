module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem w434403 (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (E : WeierstrassCurve ℚ_[p]) : w990196 W (C • E) ↔ w990196 W E := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D * C, by rw [mul_smul, hD]⟩
  · rintro ⟨D, hD⟩
    exact ⟨D * C⁻¹, by rw [mul_smul, inv_smul_smul, hD]⟩

private theorem w515909 (C : VariableChange ℚ_[p]) (E : WeierstrassCurve ℚ_[p]) :
    w125112 (C • E) = w125112 E := by
  ext f
  simp only [w125112, Set.mem_ofPred_eq, w434403]

private theorem w212038 (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    (C • E).baseChange ℚ_[p] = C.baseChange ℚ_[p] • E.baseChange ℚ_[p] :=
  (map_variableChange E C _).symm

theorem w979853 : w936069 := by
  intro C E
  unfold v579723 w171622
  refine finprod_congr fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [w212038, w515909]

end w387988.w007212
