import P.M34928
import P.M40077
import P.M32890

namespace w439130.v262029.w374723.w410618
open w439130 w439130.V w439130.V.w618655 w439130.w832602

private theorem w408690 : w971860 :=
  w350765 w850248.w130639 w850248.w207820 w850248.w122785
    (w850248.w125583 w852117) w850248.w929561 w972680.w383526
    w972680.w864393 w972680.w723419 w972680.w148485
    v665907.w838263 w140429 w899681 Field.w013826 Field.w615318
    Field.w390934 Field.w595493 Field.w164784 Field.w144316
    Field.w253166 Field.w686574 Field.w223224 Field.w314193
    Field.w293407 Field.w338706 Field.w121153 Field.w946423
    Field.w144541 Field.w694943 Field.w627316

private theorem w302579 : w863452 :=
  v633830.w763276 w174552 v633830.w844262 v633830.w719839

private theorem w863047 : w329741 :=
  w118543 w850248.w130639 w850248.w122785 v665907.w729029 v878938.w448752
    w874488.w716125 w874488.w184405 w140429 w899681 Field.w164784
    Field.w144316 w798481.w250979 w798481.w800121 w798481.w441173
    w798481.w044061 w798481.w942175 w798481.w833285 w798481.w785298 w798481.w613709
    w798481.w534922 w798481.w174525 w798481.w189232 w798481.w422456
    w798481.w226809 w798481.w528527 w798481.w348893 w798481.w518379

theorem w636256 : w702270 := by
  intro G h₀ hc G' hG'
  have up : ∀ i j, v383889 i G (w126701^[i + j] G) := (w174552 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, w767388 (w126701^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (w174552 _ ih).2.2.1
  have mid : ∀ i j, v383889 j (w126701^[i] G) (w126701^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : w349687 (w126701^[4] G) :=
    w408690 _ _ (mid 3 1) (fun _ h => w439130.w832602.w673938 _ _ ⟨h₀, h⟩) fun _ h => w374404.w550878 _ _ ⟨h₀, h⟩ hc
  have hn : w634614 (w126701^[4] G) :=
    w310451 _ _ ((w174552 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  have top : v383889 1 (w126701^[6] G) G' :=
    ⟨good 6, fun b => by rw [← Function.iterate_add_apply]; exact hG' b⟩
  exact w863047 _ _ top (fun _ h => w439130.w832602.w673938 _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => w302579 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end w439130.v262029.w374723.w410618
