module
public import P.M33339

@[expose] public section

namespace w439130.v262029.v131027

open w387988 w351061 Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace w345027

private theorem w005447 (p : ℕ) :
    (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem w534361 (hE : w624997) {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k)
    (a : Fin 2 → ZMod p) (g : ModularForm (Gamma p) k)
    (hg : ∀ τ, (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) (m : ℕ) :
    (qExpansion p g).coeff m = w663043 p k a m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w713276 : (2 * π * Complex.I) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  refine (ModularFormClass.qExpansion_coeff_unique hp (w005447 p) (fun τ => ?_) m).symm
  have hτ : g τ = ((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0 := by
    rw [← hg τ, inv_mul_cancel_left₀ w713276]
  rw [hτ]
  simpa only [smul_eq_mul] using hE p k a τ hk

end w345027

theorem w717653 : w345027 := by
  intro hF hE hG p k _ hk
  choose g hg using hF p k hk
  refine ⟨g, hg, fun σ t ht a m => ?_⟩
  rw [w345027.w534361 hE hk a (g a) (hg a) m,
    w345027.w534361 hE hk _ (g _) (hg _) m]
  exact hG p k σ t ht a m

end w439130.v262029.v131027
