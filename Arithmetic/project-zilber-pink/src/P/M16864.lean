module
public import P.M79573
public import P.M47655
public import P.M49614
public import P.M33725
public import P.M62792
public import P.M04985
public import P.M34007
public import P.M37390
public import P.M53281
public import P.M11712
public import P.M21570
public import P.M68547
public import P.M55709
public import P.M94729
public import P.M40307
public import P.M62793
public import P.M44003
public import P.M97498
public import P.M91631
public import P.M05314
public import P.M29969
public import P.M22916
public import P.M55188
public import P.M61529
public import P.M24351
public import P.M26959
public import P.M42051
public import P.M70946
public import P.M70666
public import P.M92777
public import P.M84461
public import P.M99121
public import P.M81992
public import P.M82752
public import P.M25033
public import P.M07038
public import P.M14298
public import P.M17200
public import P.M57876
public import P.M32478
public import P.M72312
public import P.M78172
public import P.M70580
public import P.M15241
public import P.M11858
public import P.M13459
public import P.M28247
public import P.M00548
public import P.M76845
public import P.M30460
public import P.M79117
public import P.M95086
public import P.M76007
public import P.M56908
public import P.M93556
public import P.M91956
public import P.M06508
public import P.M46552
public import P.M22235
public import P.M24783
public import P.M79246
public import P.M39646
public import P.M51598
public import P.M28815
public import P.M10847
public import P.M98859
public import P.M70109
public import P.M80062
public import P.M92367
public import P.M16280
public import P.M81055
public import P.M22001
public import P.M68552
public import P.M42663
public import P.M44820
public import P.M47798
public import P.M38892
public import P.M48881
public import P.M66108
public import P.M43758
public import P.M41714
public import P.M55787
public import P.M70047
public import P.M37199
public import P.M31647
public import P.M20021
public import P.M90299
public import P.M51604
public import P.M34830
public import P.M63911
public import P.M79849
public import P.M80428
public import P.M72393
public import P.M37705

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w634660
    (w994792 : w031885) (hχ : w446931)
    (w781847 : w006818) (w733848 : w277443)
    (hprime : w036464) (w450238 : w821816)
    (w573381 : w343133) (w357609 : w252866) (hInj : w533293)
    (w248287 : w906586) (w625042 : w533939) (w922230 : w262013)
    (w147258 : w637888) (w776756 : w861045) (w513829 : w364802)
    (w794837 : w712227) (w654203 : w630291)
    (w090827 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w610492 g M) :
    w785406 := by
  have hU : ∀ g : ℕ, w574196 g := w135314 w342018
  obtain ⟨hdesc, w421934⟩ := w834397 w608358
    w394652 w186832 w135314
    w037557 w166538
    (fun g M => w452150 (g := g) (M := M)) w179030
    w342018 (fun g M => w955429 (g := g) (M := M))
    w147838 w958872 w522252
  have w789555 : w566916 := w247802 w248287 w625042 w922230 w147258 w776756
    hInj w513829 w877001 w794837
  have hconj : w975776 := w588038 w855702 hdesc
    w421934 w454311 w152712 w994792 hχ w331960
    w573381 w789555 w230246 w159299 w076260
    hprime w450238 w510803 w960393 w430893
  have w059815 : w235713 := w648470 hInj w573381
  have w655883 : w305893 := w041077 w059815
    (w538074
      (w748608 w897104 w417976))
  have w177180 : w882390 := w326800 w248287 w625042 w922230 w147258
    w776756 hInj w513829 w877001 w794837 w573381
    (w779470 w059815 w655883)
  have w660487 : w253913 := w663225
    w476435
    (w934576 w476435
      w877001 w357609)
    (w727564 w248287 w625042 w922230 w147258 w776756 hInj w513829
      w368631 w794837)
  have w790699 : w536449 :=
    w964537 w177180 w049857 w994792 w660487
  have w389245 : w197130 := w657822 hχ
    w225577 (w371153 w733848 w781847 w049857)
    (w655434 w994792 hχ w660487)
    (w717202 w300926
      w444611 w721722 w428374
      w507717
      (w629398 w003567
        (w035580 w599598
          w211210))
      w541576 w516196)
  have w852881 : w603430 := w654239
    w052142 w831966 w090827 w177180 w790699 w389245
    (w697893
      (w272720 w036126))
    w183793 w225577 w626970
    w459582 w122713 hχ
    (fun g M => w522163 (w795088 (g := g) (M := M))
      (w902860 g M) (hU g))
  have w168006 : ∀ (g M : ℕ) (hM : 0 < M), w818856 g M hM := fun g M hM =>
    w286071 g M hM
      (w726646 g M hM (w795088 (g := g) (M := M))
        (w902860 g M) (hU g) (w925190 g M hM))
  have hN := w164651 w852881 w168006 (w704879 w992827)
    (w258728 (w999096 w459582 w578327)
      w779077 w459582)
    (w156607 w450238) w654203 w626970 w654403
    w447517 w379301 w781847 hχ w230246
  have hB := w631066 w481476 w711548
    w862285 w608528 w859112
    w573225 w474628 w770243 hχ
    (w251355 w090827)
  exact w673001 w553001 w447517
    w691043 w230246 w942842
    w918312 w379301 hconj hN hB

end w439130.w611278

