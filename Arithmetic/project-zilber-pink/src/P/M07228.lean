import P.M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

theorem w254418 (w394080 : w682807) (w132151 : w296552)
    (product : w803675) (levels : w043785) (base : w061620) :
    w154204 fun S U lam _ => w855795 S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.w868376; omega
  obtain ⟨w405995, w499190⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := w394080 p W (o + 1) _ ξ _ (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) (fun y => (X.w284285 y).map hφ)
    hξ.2 hξ.1.1 w405995 w499190
  have w265173 := w132151 p W (o + 1) _ ξ _ _ odd hξ.1.1 w405995 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 w405995 w265173 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem w761022 (w394080 : w682807) (w132151 : w296552)
    (product : w803675) (levels : w043785) (base : w061620) (w572015 : w770545) :
    w074784 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact w572015 p W Dg S U lam m hU hI ok full agree
    (w254418 w394080 w132151 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end w439130.w906888.w565755
