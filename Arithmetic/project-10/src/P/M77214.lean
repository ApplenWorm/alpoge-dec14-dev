module
public import P.M46336
public import P.M17801
public import P.M17092
public import P.M21251
public import P.M93246
public import P.M59022
public import P.M54930
public import P.M35384
public import P.M26292
public import P.M12255
public import P.M80502
public import P.M04395
public import P.M14125
public import P.M93676
public import P.M50918
public import P.M89690
public import P.M40742
public import P.M98868
public import P.M51362
public import P.M94404
public import P.M62801
public import P.M07290
public import P.M17845
public import P.M33443
public import P.M68911
public import P.M05386
public import P.M92239
public import P.M48083
public import P.M69419
public import P.M07081
public import P.M17637
public import P.M94459
public import P.M70426
public import P.M99788
public import P.M61615
public import P.M14287
public import P.M46081
public import P.M05801
public import P.M33611
public import P.M46011
public import P.M07697
public import P.M41611
public import P.M00563
public import P.M34695
public import P.M06585
public import P.M23416
public import P.M33261
public import P.M05976
public import P.M75585
public import P.M57600
public import P.M84638
public import P.M90832
public import P.M96800
public import P.M67667
public import P.M61343
public import P.M24668
public import P.M15598
public import P.M94812
public import P.M59621
public import P.M41529
public import P.M10062
public import P.M68468
public import P.M17908
public import P.M96814
public import P.M21531
public import P.M78388
public import P.M96519
public import P.M59016
public import P.M23862
public import P.M19308
public import P.M09998
public import P.M61306

@[expose] public section

namespace w387988.w007212

open w351061 w387988.w304991

theorem w810140 : w683393 :=
  w308351 w769958 w368875
    (w890009 w232651 w311472)
    (w842119 w232651) w379762

theorem w825757 : w047166 := w511264 w810140

theorem w375609 : w304563 :=
  w704800 w243360 w604592 w075236
    w436142

theorem w581742 : w747375 := w930415 w375609

theorem w544101 : w630337 :=
  w328719 w581742 (w043473 w379762)

theorem w109162 : w551861 w943603 :=
  w695673 w224946 w831728
    w379762

theorem w518726 : w900096 :=
  w807796 w825757
    (w763827 w903856 w671366 w379762)

theorem w734365 : w468904 :=
  w918552 w518726

theorem w488690 : w711561 :=
  w410404 w132746 w323472
    w979853 w734365

theorem w975988 : w102463 := w657943 w212959

theorem w271296 : w277188 :=
  w599083 w512652 w975988 w149855

theorem w524228 : w824357 :=
  w940196
    (w218841 w139376 (w737479 w943930)
      w854287
      (w553674 w943930 (w737479 w943930)))
    w525339

theorem w941500 : w977526 := w992768 w217441

theorem w052007 : w961518 := w890817 w941500

theorem w720754 : w277419 :=
  w344695 w271296
    (w167012 w271296 w222886 w524228
      w052007)
    w524228 w052007

theorem w415491 : w653225 :=
  w232830 w720754 w525339 w052007
    w669915

theorem w168446 : w018133 :=
  w574960
    (w752349 w236033 w604247 w807143
      w778005 w669915 w011039 w191527)
    w669915

theorem w722124 (C₁ C₂ : ℕ → ℕ) (h₁ : w711870 C₁)
    (h₂ : w828967 C₂) : w582119 C₁ C₂ :=
  w552760 h₁ h₂ (w642107 w977945) w977945
    w191527 w466443
    (w828700
      (w324250 w466443 w222886)
      (w095911 w466443 w222886)
      w149855)
    (w741003 w168446 w975988 w149855)
    (w760653 w414690
      (w049433 w466443) w466443)
    w685414 w478338 w880160 w256992

theorem w588499 : w042421 :=
  w929333 w004115 w914034
    w722124 (w642107 w977945) w669915
    w720754 w410012 w728413

theorem w081597 : w307264 :=
  w908885 w588499
    w109162 w488690

theorem w991284 : w445234 :=
  w077579 w081597

theorem w853487 : w239258 :=
  w021401 w991284 w415491
    w109162 w304530

theorem w040783 : w990686 :=
  w975725 w219750

theorem w713761 (hA : w553820)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ w381151 C) :
    ∃ D : ℕ → ℕ, Computable D ∧ w375765 D := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  exact ⟨_, w040783 K C hK hC, w081597 K C hK' hC'⟩

end w387988.w007212
