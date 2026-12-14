module
public import P.M65650

@[expose] public section

noncomputable section

namespace w439130.w611278

private lemma w689493 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    (m : w219925 L K g) (c : L) (hc : c ≠ 0) :
    ((m.smul c hc).coeff : K) = algebraMap L K c * (m.coeff : K) := by
  show ((algebraMap L m.ring c * m.coeff : m.ring) : K) = _
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]

theorem w446917 : w543717 := by
  intro g L K _ _ _ _ m c hc L' K' _ _ _ _ _ _
  show algebraMap K K' ((m.smul c hc).coeff : K) • exteriorPower.ιMulti K' g
      (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K))) = _
  rw [w689493, map_mul, ← IsScalarTower.algebraMap_apply, mul_smul]
  rfl

end w439130.w611278
