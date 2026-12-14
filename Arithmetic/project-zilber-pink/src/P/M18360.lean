module

public import P.M96269
public import P.M60539

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w423731 (e : κ ≃ ι) (X : M.Sub κ) : w553964 (M := M) (X.v663963 (w996693 R e)) = w553964 X := by
  have hbot : v747052.Sub.v663963 (M := M.tov747052) (w996693 R e) (⊥ : M.Sub κ) = ⊥ := by
    ext x
    simp only [w336600, v254729, Submodule.mem_bot]
    refine ⟨fun hx => funext fun i => ?_, fun hx => by subst hx; rfl⟩
    simpa using congrFun hx (e.symm i)
  have htop : v747052.Sub.map (M := M.tov747052) (w996693 R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp only [w708436, v909321, Submodule.mem_top, true_and, iff_true]
    exact ⟨y ∘ e.symm, by ext; simp⟩
  rw [w361357 (w996693 R e), v116500, htop, top_inf_eq, hbot, inf_bot_eq, w629957, add_zero]

omit [Fintype κ] in
theorem w487361 [Finite κ] {S : κ → M.Sub ι} {y} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact w942522.trans (by simp)

theorem w669972 {t : Matrix κ ι R} (h : v747052.Sub.v663963 (M := M.tov747052) t ⊥ = ⊥)
    (A : M.Sub ι) : w553964 (M := M) (A.map t) = w553964 A := by
  rw [w361357 t A, h, inf_bot_eq, w629957, add_zero]

end w322504
end w357961
