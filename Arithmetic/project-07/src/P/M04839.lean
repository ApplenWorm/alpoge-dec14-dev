module
public import P.M12374
public import P.M10341
public import P.M23685
public import P.M85713
public import P.M10649
public import P.M46050

@[expose] public section

namespace w439130.V.w214750
open w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w618655.w798481 w439130.v262029.w374723.Field

theorem w342179 (gate : w015205) : w549571 := by
  intro G G' hG hc
  have g₀ := hG.1
  have g₁ := g₀.w126701
  have h₀ : w767388 (w126701 (w126701 (w126701 G))) := g₁.w126701.w126701
  have la : w855058 (w126701 (w126701 (w126701 G)))^[99 ^ 0] v074912.v602443 := fun _ h => w673938 _ _ ⟨g₀, h⟩
  have w894435 : w855058 (w126701 (w126701 (w126701 G)))^[99 ^ 0] w731413 := fun _ h => gate _ _ ⟨g₀, h⟩ hc
  have am := g₀.w858901 0 fun _ h => v074912.w399050 _ _ h
  have w425014 := g₁.w049585 fun _ h => v074912.w856862 _ _ h ((am.next g₀).at g₁ 0)
  have am := ((am.next g₀).next g₁).next g₁.w126701
  have w425014 := w425014.next g₁.w126701
  have cr := h₀.w858901 0 fun _ h => v074912.w351493 _ _ h (am.at h₀ 0) (w425014.at h₀ 0)
  have he := h₀.w858901 0 fun _ h => w140429 _ _ h
  have ta := h₀.w858901 0 fun _ h => w899681 _ _ h
  have w613781 := h₀.w858901 0 fun _ h => w164784 _ _ h (la.at h₀ 0)
  have w156232 := h₀.w858901 1 fun _ h => w144316 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.w858901 0 fun _ h => w253166 _ _ h (la.at h₀ 0)
  have ge := h₀.w858901 0 fun _ h => w686574 _ _ h (la.at h₀ 0)
  have ex := h₀.w858901 0 fun _ h => w223224 _ _ h (la.at h₀ 0)
  have w097175 := h₀.w858901 1 fun _ h =>
    w293407 w972680.w864393 w972680.w723419 w972680.w148485
      (w314193 w972680.w383526) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.w858901 2 fun _ h => w338706 _ _ h (la.at h₀ 2) (w097175.at h₀ 2) (w894435.at h₀ 2)
  have w723876 := h₀.w858901 0 fun _ h => w946423 _ _ h (la.at h₀ 0)
  have co := h₀.w858901 1 fun _ h =>
    w144541 (w121153 w850248.w207820 w850248.w122785)
      (w850248.w125583 (w850248.w300746 w850248.w207820 w850248.w550607
        w850248.w464224 w850248.w850077))
      w850248.w929561 w850248.w122785 _ _ h (la.at h₀ 1) (de.at h₀ 1) (w723876.at h₀ 1)
  have w910061 := h₀.w858901 0 fun _ h => w528527 _ _ h (la.at h₀ 0)
  exact ⟨(la.next h₀) _ hG.2, (cr.next h₀) _ hG.2, (he.next h₀) _ hG.2, (ta.next h₀) _ hG.2, (ga.next h₀) _ hG.2,
    (co.next h₀) _ hG.2, (w723876.next h₀) _ hG.2, (w613781.next h₀) _ hG.2, (w156232.next h₀) _ hG.2, (w910061.next h₀) _ hG.2⟩

end w439130.V.w214750
