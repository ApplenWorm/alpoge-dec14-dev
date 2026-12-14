module
public import P.M22359
public import P.M66345
public import P.M74234
public import P.M76998
public import P.M90090

@[expose] public section

namespace w387988

open w351061

private theorem w636706 :
    ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K → w716492 ε K :=
  fun ε K hε hε' hK h ↦ w913522 ε K hε hε' hK w065003
    (w282376 ε K hε hε' hK (w751923 ε K h))

private theorem w495191 : w103668 :=
  w408539 w806936 w143223 w742034
    w926989 w472937 w719474

private theorem w118973 : w567880 :=
  w431093 w005071 w856556 w906301

theorem w971084 (h : w811604) : w873376 :=
  h w751923 w823988

theorem w913989 (h : w101925) : w780488 :=
  h w751923 w282376

theorem w298310 (h : w703636) : w189596 :=
  h w751923 w282376 w065003 w913522

theorem w100891 (w319278 : w703636) (h : w538494) :
    w093929 :=
  (h (w298310 w319278)).1

theorem w691140 (w319278 : w703636) (h : w538494) :
    w875349 :=
  (h (w298310 w319278)).2

theorem w250980 (h : w915303) : w061707 :=
  h w022911

theorem w993265 (h : w230383) : w547547 :=
  h (w503332 w779907 w218366)
    (w506713 w838804 w275845) w636706

theorem w301577 (hDiv : w939891) (w319278 : w703636)
    (h : w713635) : w849804 :=
  h hDiv (w298310 w319278)

theorem w972811 (h : w098434) : w452682 :=
  h w369344 (w143223 w806936) w742034
    w926989

theorem w068691 (h : w042403) :
    w670095 :=
  h w075873 (w143223 w806936) w742034
    w926989

theorem w522988 (h : w877193) : w371496 :=
  h w495191 w118973

theorem w718820 (h : w574339) :
    w191551 :=
  h w495191 w118973

theorem w466206 (w701059 : w098434)
    (h : w909369) : w862580 :=
  fun A hA ↦ h A (w972811 w701059 A hA).2

theorem w885432 (w512655 : w021046) (w941219 : w223162)
    (h : w695188) : w559598 :=
  h (w941219 w425085 w816752 w512655)

end w387988
