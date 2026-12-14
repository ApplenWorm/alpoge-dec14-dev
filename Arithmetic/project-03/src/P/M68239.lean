module

public import P.M65650

@[expose] public section

noncomputable section

namespace w439130.w611278

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem w958793 {A B : Subalgebra L K} [IsFractionRing A K] (hAB : A ≤ B) :
    IsFractionRing B K := by
  refine IsFractionRing.of_field B K fun z ↦ ?_
  obtain ⟨x, y, -, hz⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨Subalgebra.inclusion hAB x, Subalgebra.inclusion hAB y, hz.symm⟩

private def v643155 (m : w219925 L K g) (R : Subalgebra L K) (hR : R.FG)
    (hle : m.ring ≤ R) : w219925 L K g :=
  haveI := m.isFractionRing
  { ring := R
    w045900 := hR
    isFractionRing := w958793 hle
    coord := fun j ↦ Subalgebra.inclusion hle (m.coord j)
    isTranscendenceBasis := m.isTranscendenceBasis
    coeff := Subalgebra.inclusion hle m.coeff
    coeff_ne_zero := by
      intro h
      apply m.coeff_ne_zero
      exact Subalgebra.inclusion_injective hle (by simpa using h) }

end w219925

open w219925 in
theorem w249971 : w896480 := by
  intro g L K _ _ _ m m'
  have hfg : (m.ring ⊔ m'.ring).FG := Subalgebra.FG.sup m.w045900 m'.w045900
  refine ⟨m.v643155 _ hfg le_sup_left, m'.v643155 _ hfg le_sup_right, le_sup_left,
    fun _ ↦ rfl, rfl, le_sup_right, fun _ ↦ rfl, rfl, rfl⟩

end w439130.w611278
