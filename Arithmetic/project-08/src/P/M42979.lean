module

public import P.M56077
public import P.M70726
public import P.M63256
public import P.M30248
public import P.M60330
public import P.M92166
public import P.M50009
public import P.M10851
public import P.M71002
public import P.M89038
public import P.M36288
public import P.M00038
public import P.M62896
public import P.M14760
public import P.M42720
public import P.M57479
public import P.M03325
public import P.M22318
public import P.M00250
public import P.M95562

@[expose] public section

namespace w387988.w593100

open w351061

theorem w977615 (hu : w778656) (hf : w513139) (hs : w023566) :
    w293809 :=
  have hg := w869032 hf
  have hn := w190062 hf
  w009085 w994097
    (w724786 w504086) w962213
    (w489599
      (w245565 hu (w466123 hg hn w714502)
        w583420 hs)
      (w243323 hu hg hn w703691))

theorem w945883 (hu : w778656) (hf : w513139)
    (hs : w023566) : w202159 :=
  have ht := w977615 hu hf hs
  have hb := w168229 hu
    (w466123 (w869032 hf) (w190062 hf)
      w714502)
    (w642076 w134423) hs
  w357116 w859689 w891563 ht
    w526578 _
    (w978910
      (w915929 w994097 w094096) w026067
      (w320294 w994097 _ hb)
      (w822732 w145659))
    (w326159
      (w453564 w994097 w183148 w473408
        w843691 ht)
      (w812680 w145659))

theorem w390494 (hr : w202159) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d, w674443 d (1 / 3600) (A d 3599)) :
    w453497 (w809979 A) ∧ w627834 (w092971 A) ∧
      w328126 (w779712 A) ∧
      w896632 (w930694 A) :=
  have hb := w439928 hr w627525 A hA
  have hh := w321680 A hb
  have he := w358109 (w480851 w145659) hh
  ⟨hb, hh, he, w629163 w216100 he⟩

theorem w395389 (hu : w778656) (hf : w513139) (hs : w023566)
    (hz : w340536) (hl : w917284) (hp : w309048) (hj : w716368) :
    w644580 := fun A hA =>
  w390494 (w945883 hu hf hs) A
    (w165065 hz hl hp hj hA)

theorem w315358 (h : w644580) : w916152 :=
  fun A hA =>
    have hs := w685044
      (w996604 w504860) _ (h A hA).1
    ⟨hs, w608348 _ hs⟩

theorem w163470 (hu : w778656) (hf : w513139)
    (hs : w023566) (hz : w340536) (hl : w917284) (hp : w309048)
    (hj : w716368) : w916152 :=
  w315358 (w395389 hu hf hs hz hl hp hj)

theorem w729756 (hu : w778656) (hf : w513139)
    (hs : w023566) (hi : w129370) (hh : w261845) (hm : w880273)
    (hg : w147991) : w964401 := fun K hK =>
  w396537 w407091 (w945883 hu hf hs) (K 82)
    (w373190 hK 82) (w448785 hi hh hm hg hK)

end w387988.w593100
