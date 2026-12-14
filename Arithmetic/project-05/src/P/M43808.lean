import P.M37230

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField w439130.v896959 w439130.F

namespace w124485

theorem w603671 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : w009707 (map f G) 0 1 = f (w009707 G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [w009707, w009707, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem w195207 {F : Type} [Field F] [NumberField F] : w168457 (0 : 𝓞 F) = 0 := by
  simp [w168457, house]

end w124485

open w124485 in
theorem w367093 : w124485 := by
  intro hAC w001722 w542852 F _ _ q G B' hq hG hsq w254759 hB' w639332
  obtain ⟨w248912, w628723⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have w791923 : w009707 (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [w603671]
    exact fun h => w254759 (hinj (h.trans (map_zero _).symm))
  obtain ⟨w795580, hsep⟩ := w001722 F q _ (hG.map _) hsq w791923
  rw [w628723] at w795580 hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at w795580
  refine w542852 F q (w193011 G) B' hq w795580 hsep hB' fun i => ?_
  rw [w248912 i]
  split_ifs
  · exact w639332 _
  · rw [w195207]; exact hB'

end w439130.w000119
