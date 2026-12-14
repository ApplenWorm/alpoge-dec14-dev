module
public import P.M84244

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.w408040

theorem w484987 : w986079 := by
  intro hC _ S hΛ K _ _ o ζ hgen ι ρ₁ _ w799057 L _ _ x y b hxy hxb hyb c hc
  let Ω := AlgebraicClosure L
  let w508956 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := w508956.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (w508956.commutes c).symm
  have hm : ∀ (u : Fin (S.r + 1) → L) (p : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun m => algebraMap L Ω (u m)) p = algebraMap L Ω (aeval u p) := fun u p =>
    w883088.w075495 (IsScalarTower.toAlgHom S.k L Ω) u p
  have hxy' : v732650 ρ₁ (fun m => algebraMap L Ω (x m)) (fun m => algebraMap L Ω (y m)) := by
    refine ⟨fun h => hxy.1 (funext fun m => (algebraMap L Ω).injective (by simpa using congrFun h m)),
      fun i => ⟨by rw [hm, (hxy.2 i).1, map_zero], ?_⟩⟩
    simp only [hm, ← map_mul, ← map_sum, (hxy.2 i).2, map_zero]
  have key := w986079.w795965 S hC hgen w799057 (hΛ b) c hc hxy'
    (by simp [hxb]) (by simp [hyb])
  apply (algebraMap L Ω).injective
  rw [map_zero, ← key, map_sum]
  simp only [map_mul, hm]

end w387988.w430892
