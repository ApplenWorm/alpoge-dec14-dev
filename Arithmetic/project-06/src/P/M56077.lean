module

public import P.M10421
public import P.M37328
public import P.M41374
public import P.M94959
public import P.M49247
public import P.M98172
public import P.M94160
public import P.M56848
public import P.M71494
public import P.M23300
public import P.M05945
public import P.M66858
public import P.M85501
public import P.M31922
public import P.M92877
public import P.M31228
public import P.M82253
public import P.M09967
public import P.M91468
public import P.M83996
public import P.M98058
public import P.M97068
public import P.M76565
public import P.M86688
public import P.M98477
public import P.M33278
public import P.M78607
public import P.M56188
public import P.M32425
public import P.M67608
public import P.M82045
public import P.M51331
public import P.M82741
public import P.M42527
public import P.M19061
public import P.M08786
public import P.M11957
public import P.M95705
public import P.M02837
public import P.M95895
public import P.M51567
public import P.M06228
public import P.M69991
public import P.M49869
public import P.M58345
public import P.M21724
public import P.M82802
public import P.M98718
public import P.M96011
public import P.M40308
public import P.M31109
public import P.M20248
public import P.M47145
public import P.M64394
public import P.M95294
public import P.M68449
public import P.M84976
public import P.M45854
public import P.M79526

@[expose] public section

namespace w387988

theorem w182116 : w419614 :=
  w746689 (w097499 w371932)
    (w595022 w371932) (w907536 w371932)

theorem w155122 : w867686 :=
  w573550 w182116 (w153687 w247395)

theorem w026067 : w267284 :=
  w698965 w547844 w998780
    (w277220 (w569686 w273512)
      w155122 w998780)

theorem w843691 : w959810 :=
  w276598 w994097 w026067

theorem w869032 : w308234 := fun hf =>
  have ha := w857125 hf w597493 w889080
  w298751 hf (w745491 hf (w744110 hf))
    (w000652 ha (w054180 w597493 ha))

theorem w190062 : w093297 := fun hf =>
  have hh := w744110 hf
  have ho := w938319 hh w597493
  w339661 w428727
    (w691829 w049444 ho w889080 w428727)
    (w918650 hf hh w597493 w889080
      w049444 ho)

theorem w341136 (hu : w778656) (hf : w513139)
    (hs : w023566) : w389638 :=
  have hg := w869032 hf
  have hn := w190062 hf
  have hb := w245565 hu (w466123 hg hn w714502)
    w583420 hs
  have hc := w489599 hb
    (w243323 hu hg hn w703691)
  have ht := w009085 w994097
    (w724786 w504086) w962213 hc
  w513076 w859689 w891563 ht
    w526578
    (w498401 (w915929 w994097 w094096)
      w026067 (w282108 w994097 hb)
      (w890573 w145659))
    (w411233
      (w453564 w994097 w183148 w473408
        w843691 ht)
      (w333771 w145659))

theorem w781179 (hu : w778656) (hf : w513139) (hs : w023566)
    (hj : w269799) : w945359 := fun h =>
  w333223 (w341136 hu hf hs) w627525 (hj h)

theorem w428865 : w047325 :=
  w432809 w407091

theorem w825347 (hu : w778656) (hf : w513139)
    (hs : w023566) (hz : w653154) : w152307 := fun h =>
  w428865 (w341136 hu hf hs) (hz h)

end w387988
