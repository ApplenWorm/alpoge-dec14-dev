import P.M82213
import P.M10354

noncomputable section
namespace w439130.w285463.w733139
open LaurentSeries (derivative)
open scoped LaurentSeries

theorem w517061 : v389074 := by
  intro F K E _ _ _ _ σ Θ τ u d hΘ h
  let _ : Algebra K E⸨X⸩ := Θ.toAlgebra
  let _ : Algebra F E⸨X⸩ := (Θ.comp (algebraMap F K)).toAlgebra
  have _ : IsScalarTower F K E⸨X⸩ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w387345 : ∀ (a : K) (f : E⸨X⸩), a • f = Θ a * f := fun a f => Algebra.smul_def a f
  have hF : ∀ c : F, Θ (algebraMap F K c) = algebraMap E _ (σ c) := fun c => RingHom.congr_fun hΘ c
  have hsF : ∀ (c : F) (f : E⸨X⸩), c • f = σ c • f := fun c f => by
    rw [← w126372.w437882, ← hF]
    exact Algebra.smul_def c f
  let L : K →ₗ[F] E⸨X⸩ :=
    { toFun := fun u => derivative E (Θ u)
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, hF, w126372.w437882, map_smul, hsF] }
  let δ : Derivation F K E⸨X⸩ := Derivation.mk' L (fun a b => by
    change derivative E (Θ (a * b)) = a • derivative E (Θ b) + b • derivative E (Θ a)
    rw [map_mul, w126372.v551853, w387345, w387345])
  let φ := δ.liftKaehlerDifferential
  have hφ : ∀ u, φ (KaehlerDifferential.D F K u) = derivative E (Θ u) := fun u =>
    δ.liftKaehlerDifferential_comp_D u
  rw [← hφ, h, map_smul, hφ, w387345]

end w439130.w285463.w733139
