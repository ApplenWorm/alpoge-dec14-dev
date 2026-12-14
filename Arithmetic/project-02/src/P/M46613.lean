import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

theorem w011478 : v652689 := by
  intro L K L' K' _ _ _ _ _ _ φ p t t' c y c' y' hφ h
  classical
  have hinj := (algebraMap L' K').injective
  choose w717434 w167712 using hφ
  let ψ : L →+* L' :=
    { toFun := w717434
      map_one' := hinj (by rw [w167712]; simp)
      map_mul' := fun a b => hinj (by rw [map_mul, w167712, w167712, w167712]; simp)
      map_zero' := hinj (by rw [w167712]; simp)
      map_add' := fun a b => hinj (by rw [map_add, w167712, w167712, w167712]; simp) }
  let _ : Algebra L L' := ψ.toAlgebra
  let _ : Algebra K K' := φ.toAlgebra
  let _ : Algebra L K' := (φ.comp (algebraMap L K)).toAlgebra
  have _ : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq (fun a => (w167712 a).symm)
  have _ : SMulCommClass L' K K' := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
  let M := KaehlerDifferential.map L L' K K'
  let G : Ω[K⁄L] [⋀^Fin p]→ₗ[K] ⋀[K']^p Ω[K'⁄L'] :=
    { ((exteriorPower.ιMulti K' p).toMultilinearMap.restrictScalars K).compLinearMap
        (fun _ => M) with
      map_eq_zero_of_eq' := fun v i j w573381 hij =>
        (exteriorPower.ιMulti K' p).map_eq_zero_of_eq (fun k => M (v k)) (by simp [w573381]) hij }
  let F := exteriorPower.alternatingMapLinearEquiv G
  have key : ∀ (d : K) (z : Fin p → K),
      F (d • V.w052580.w172914 L p z) = φ d • V.w052580.w172914 L' p (φ ∘ z) := by
    intro d z
    rw [map_smul]
    simp only [V.w052580.w172914, F, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rw [← algebraMap_smul K']
    refine congrArg (algebraMap K K' d • ·) ?_
    show exteriorPower.ιMulti K' p (fun i => M (KaehlerDifferential.D L K (z i))) = _
    congr 1
    funext i
    exact KaehlerDifferential.map_D L L' K K' (z i)
  have hF : ∀ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
      F (v489398 L c y) = v489398 L' (φ ∘ c) (fun a => φ ∘ y a) := by
    intro t c y
    simp only [v489398, map_sum, key]
    rfl
  rw [← hF, ← hF, h]

end w439130.w691679
