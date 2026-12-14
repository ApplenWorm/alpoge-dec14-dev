import P.M34928
import P.M12374
import P.M32890

namespace w439130.v262029.w374723.w410618
open w439130 w439130.V w439130.V.w618655 w439130.V.w214750

theorem w324269 : w934365 := by
  intro G h₀ hc
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  let w564485 := V.w661399
  let lattice := V.w658402
  let w392772 := v801307.w392772 v801307.w692435 v801307.w869169
  let denominator := v801307.w053685 v801307.w692435
  have wi := h₀.w858901 0 fun _ h => v477383.w439930 _ _ h hc
  have w398810 := h₀.w858901 0 fun _ h => v477383.w568140 _ _ h
  have al := h₀.w858901 1 fun _ h => v477383.w841533 w564485 _ _ h (w398810.at h₀ 1)
  have sp := h₀.w858901 0 fun _ h => v477383.w605143 _ _ h
  have sh := h₀.w858901 0 fun _ h => (v477383.w037588 lattice _ _ h).2
  have st := h₁.w049585 fun _ h => v477383.w052170 w392772 _ _ h ((wi.next h₀).at h₁ 0)
    ((al.next h₀).at h₁ 0) ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.w049585 fun _ h => v477383.w474198 _ _ h
  have ws := h₁.w049585 fun _ h => v477383.w357785 _ _ h
  have he := h₂.w858901 0 fun _ h => w140429 _ _ h
  have re := h₂.w858901 0 fun _ h => (v477383.w037588 lattice _ _ h).1
  have w492569 := h₂.w858901 0 fun _ h => v477383.w799549 w564485 _ _ h
  have w845128 := h₂.w858901 1 fun _ h => v477383.w930052 _ _ h (w492569.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have w470490 := h₂.w858901 1 fun _ h => v477383.w107240 w392772 denominator _ _ h (re.at h₂ 1)
  have w419095 := h₂.w858901 0 fun _ h => v477383.w184258 _ _ h
  have w530770 := h₂.w858901 0 fun _ h => v477383.w931891 w564485 _ _ h (sp.at h₂ 0)
  have w425014 := h₂.w858901 2 fun _ h => v477383.w402613 denominator _ _ h (w845128.at h₂ 2) (w470490.at h₂ 2) (w419095.at h₂ 2)
    (w530770.at h₂ 2) (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.w858901 0 fun _ h => v477383.w992722 _ _ h (rj.at h₂ 0)
  have w925231 := h₂.w858901 0 fun _ h => v477383.w901169 _ _ h
  have fd := h₂.w858901 1 fun _ h => v477383.w286412 v748001.v452367 _ _ h (tr.at h₂ 1)
  have pf := h₂.w858901 3 fun _ h => v477383.w126252 v477383.w878301 _ _ h (ws.at h₂ 3) (w925231.at h₂ 3)
    (fd.at h₂ 3) (w425014.at h₂ 3)
  have top : w855058 (w126701^[3] G) fun G' => v477383.w457236 G' fun _ => True := pf.next h₂
  simpa only [← Function.iterate_add_apply] using w577203 (h₀.w812168 3) top 5

end w439130.v262029.w374723.w410618
