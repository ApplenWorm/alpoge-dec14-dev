import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v879065 w439130.v262029.w374723.w374404

namespace w330611

theorem w168806 {A G' : ℕ → ℕ} (hG' : ∀ b, w126701^[8] A b ≤ G' b) (b : ℕ) :
    w126701^[4] (w126701^[4] A) b ≤ G' b := by
  rw [← Function.iterate_add_apply]
  exact hG' b

theorem w492557 {G : ℕ → ℕ} (h : w767388 G) (loc : w855058 G v349236) (w719260 : w980052 G) :
    w855058 (w126701^[4] G) w990610 := fun G' hG' => by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, w654577, -⟩ := loc _ fun _ => le_rfl
  have top : ∀ b, (w126701^[3] G)^[99 ^ (0 + 1)] b ≤ G' b := fun b =>
    ((h.w812168 3).w111181 (by norm_num) b).trans (by
      rw [← Function.iterate_succ_apply' w126701 3 G]
      exact hG' b)
  exact w233444.w977238 w214765.mono w233444.base w233444.minpoly w519636.tangent _ _ _ _
    (w149455 h 0 top) la ta w654577 w719260 (w218304 w233444 h loc)

end w330611

theorem w743219 (w719260 : w244567) : w330611 := fun A base G' hG' => by
  have hA : w767388 A := base.1
  have loc : w855058 (w126701^[4] A) v349236 := w577203 hA base.2.2.1 4
  exact w330611.w492557 (hA.w812168 4) loc (w719260 A base _ fun _ => le_rfl) G'
    (w330611.w168806 hG')

end w439130.v262029.w374723.w410618
