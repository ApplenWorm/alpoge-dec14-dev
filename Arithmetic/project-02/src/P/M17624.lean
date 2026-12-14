import P.M20203

namespace w439130.w902588.v349236

theorem v524025 (h1 : w075061) (h2 : w314735) (h3 : w322220) (h4 : w729607) (h5 : w789479) (w911673 : w791722)
    (h7 : w617468) (w376869 : w317058) (w004267 : w415993) (w754179 : w525680) (w206190 : w720744) (h12 : w403711) (h13 : w506178)
    (w428469 : w881934) (w147580 : w868326) (w306891 : w315469) (w299581 : w502453) (w643135 : w096397) (w164070 : w947228)
    (w739633 : w351401) (h21 : w314874) (w209487 : w190637) (G : w186652) : w454377 :=
  have sk := h2 G.w482450 (h1 G.w482450)
  have w806244 := h4 G
  have w293067 := h5 G w806244
  have co := h7 G
  have cl := w376869 G co
  have un := w004267 G w806244 co cl
  have fa := w754179 G w806244 co cl un
  have la := w206190 G h3 w806244 co fa
  have va := h12 G co la
  have ge := w164070 G sk co cl w293067.1 w293067.2
  have de := w739633 G sk w806244 ge.1 ge.2
  ⟨sk, h3, w293067.2, co, fa, w428469 G co la va, w147580 G co cl fa, w299581 G co fa va (w306891 G co fa), w643135 G co cl fa, de,
    h21 G sk w806244 (w911673 G w806244) va (h13 G co cl fa) de, w209487 G.w482450, ge.2, w806244, w293067.1, cl, un, ge.1⟩

end w439130.w902588.v349236
