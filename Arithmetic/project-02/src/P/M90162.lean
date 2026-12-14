import P.M60032
import P.M25471

namespace w439130.V.w052580
open w596018

theorem w482211 : w353236 :=
  w982776 (w538884 w934060 w387224
    w884930 w060455 w001613 w439284 w093331)
    w884930 w974879 w745965 w072966

theorem w421229 : w628910 w380778 ∧
    (∀ i, w481650.w670745 w380778 0 (w463685 i)) ∧
    (∃ (g : ℕ) (d : w481650.w001041 w380778)
      (T : Fin w481650.dim → Fin (w481650.M + 1)), w354503 g d T w463685) ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      ∃ (P : w481650.v294081 (IntermediateField.adjoin ℚ {x})) (ξ : IntermediateField.adjoin ℚ {x}),
        (ξ : F) = x ∧ P.pt ∉ w380778.support ∧ w223183 P w481650.coord ![1, ξ] ∧
          w223183 P w463685 ![1, ξ] := by
  have w667821 := w283390
  have w399135 := w424881 (w492454 w667821)
  have w240350 : w628910 w380778 := fun y =>
    ⟨w995366 w667821 y, w774664 w667821 w399135 y⟩
  obtain ⟨g, d, T, h⟩ := w482211 ℚ w481650 w380778 w240350 _ w463685
  refine ⟨w240350, w898809 w399135, ⟨g, d, T, h.1, h.2.1, h.2.2.2⟩, fun F _ _ x h₀ h₁ => ?_⟩
  obtain ⟨P, s, hs, hP⟩ := w729438 w667821 F x
  exact ⟨P, _, rfl, w093634 w399135 _ P s _ hs hP (fun h => h₀ (congrArg Subtype.val h))
    (fun h => h₁ (congrArg Subtype.val h)), w619911 _ P s _ hs hP⟩

theorem w426529 (G : ℕ → ℕ) (h : w845069 G) : w351061.w162257 :=
  w331932 (w150433 w482211 G h)

end w439130.V.w052580
