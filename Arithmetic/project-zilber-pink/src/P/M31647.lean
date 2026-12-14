module
public import P.M39175

@[expose] public section

noncomputable section

namespace w439130.w611278

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def w484610 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def w384997 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (w484610 L K L' K')

private lemma w311590 (v : Fin g → Ω[K⁄L]) :
    w384997 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [w384997, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma w474139 (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    w384997 L K L' K' (k • x) = algebraMap K K' k • w384997 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

private lemma w142035 (f : Fin (g + 1) → K) :
    w384997 L K L' K' (w439020 L f) =
      w439020 L' (fun j => algebraMap K K' (f j)) := by
  simp only [w439020, map_sum, w474139, w311590, KaehlerDifferential.map_D,
    map_mul, map_pow, map_neg, map_one]

private lemma w236502 [NumberField L] (m : w219925 L K g) :
    w384997 L K L' K' (m.w876779 L K) = m.w876779 L' K' := by
  rw [w219925.w876779, w219925.w876779, w474139, w311590]
  simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

end Transport

theorem w859112 : w243226 := by
  intro g L K _ _ _ _ m L' _ _ _ K' _ _ _ _ _ _ f e h
  rw [← w142035 L K L' K', h, w474139, w236502]

end w439130.w611278
