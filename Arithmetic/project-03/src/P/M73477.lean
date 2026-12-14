module
public import P.M54826

public section

noncomputable section

namespace w439130.w611278

open KaehlerDifferential

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma w993519 : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] w993519

variable (g L K L' K') in
private def w994077 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j w573381 hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [w573381]) hij }

variable (g L K L' K') in
private def w384997 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (w994077 g L K L' K')

private lemma w531525 (c : K) (x : Fin g → K) :
    w384997 g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, w384997, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [w994077]

theorem w689562 : w265787 := by
  intro g L K _ _ _ _ m m₀ a L' K' _ _ _ _ _ _ _ _ h
  have h' := congrArg (w384997 g L K L' K') h
  simp only [w219925.v489398, ← smul_assoc, smul_eq_mul] at h'
  rw [w531525, w531525, map_mul, mul_smul,
    ← IsScalarTower.algebraMap_apply] at h'
  exact h'

end w439130.w611278
