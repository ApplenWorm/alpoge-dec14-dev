import P.M26994

namespace w439130.w902588.w880667

theorem v524025 (h1 : w196453) (h2 : w305950) (h3 : w375869) (h4 : w234341) (h5 : w707204) (w911673 : w187602)
    (h7 : w461619) (w376869 : w883143) (w004267 : w535920) (w754179 : w785061) (w206190 : w109150) (h12 : w041364)
    (h13 : w631774) (w428469 : w888355) (w147580 : w180719) (w306891 : w066810) (w299581 : w031468) (w643135 : w254611)
    (w164070 : w937280) (w739633 : w022149) (h21 : w294174) (G : w186652) (K : w454377) :
    w527779 ∧ (w290191 → w277282) :=
  have ev := h1 G.w482450
  have w733344 := h2 G.w482450 K.skel ev
  have rr := h3 G.w482450 K.skel w733344
  have re := h4 G K
  have w779923 := h7 G K
  have cn := w376869 G K w779923
  have w590779 := w754179 G K re cn (w004267 G K w779923) rr
  have mv := h12 G.w482450
  ⟨⟨w590779.1, rr, w590779.2, w206190 G K w779923 cn, ev, w733344, re, w911673 G K w733344 re (h5 G K), w779923, cn, mv⟩, fun N =>
    have nu := w299581 G K N cn
    have hb := w164070 G mv (h13 G.w246212) nu w643135
    h21 G mv (h13 G.w246212) (w306891 G K N cn (w428469 G.w482450) (w147580 G K.gaussSum)) nu w643135 hb (w739633 G mv nu hb)⟩

end w439130.w902588.w880667
