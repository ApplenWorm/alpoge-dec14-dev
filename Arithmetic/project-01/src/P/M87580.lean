module
public import P.M16864
public import P.M84517
public import P.M22103
public import P.M83496
public import P.M89768
public import P.M98361
public import P.M37705
public import P.M15187
public import P.M48801
public import P.M23091
public import P.M44076
public import P.M89219
public import P.M06357
public import P.M55440
public import P.M15070
public import P.M11308
public import P.M07088
public import P.M23634
public import P.M85905

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w975261
    (w497565 : w432148) (w397661 : w920101)
    (w958802 : w972006) (w904575 : w221487)
    (w946148 : w467918) (w272140 : w702094)
    (w162609 : w747408) (w089567 : w003043)
    (w015744 : w218138) (w615902 : w941626)
    (w324494 : w785172) (hBD : w235184) (w768197 : w963707)
    (w094007 : w399937) (w280628 : w891226) (w409370 : w009592)
    (w357609 : w252866) (w951788 : w397741)
    (w143748 : w903409) (w654203 : w630291)
    (w090827 : w719317) :
    w785406 := by
  have w994792 : w031885 := w464995 (w324494 hBD)
  have hχ : w446931 := w105417
  have w733848 : w277443 := w820846
  have w781847 : w006818 := w787973 w998996
    (w462823 w998996 w476814
      w484844) w317927 w049857
    w392522
  have hprime : w036464 := w114409 w459582
  have w450238 : w821816 := w379061 w459582
    w925158 w951788 w768197
  have w638264 : w680413 := w321363 w280628 w357609
  have w221389 : w285509 := w497565 w357609
  have w133356 : w417626 := w397661 w250189 w357609 w280628
    w925158 w606140
  have hJ2 : w455215 := w958802 w925158 w357609 w133356
  have w238992 : w987017 := w904575 w143748 w357609 w094007
  have hN2 : w130857 := w946148 w227491 w238992 w409370 w280628 hJ2
  have w789555 : w566916 := w272140 hN2 w877001 w221389
  have hU : ∀ g : ℕ, w574196 g := w135314 w342018
  obtain ⟨hdesc, w421934⟩ := w834397 w608358
    w394652 w186832 w135314
    w037557 w166538
    (fun g M => w452150 (g := g) (M := M)) w179030
    w342018 (fun g M => w955429 (g := g) (M := M))
    w147838 w958872 w522252
  have hconj : w975776 := by
    intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1, one_pos, fun M hM _ => w430893 M hM⟩
    obtain ⟨M₁, hM₁, h₁⟩ := w615902 w994792 hχ w331960 w357609 w789555
      w230246 g
    refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
    have w682118 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
    have h2 : 2 ≤ M := Nat.le_of_dvd hM w682118
    exact w159299 w076260 hprime w450238
      w510803 w960393 g M hM hg h2 w682118
      (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
        (w454311 w855702 g M hM (hdesc g M)
          (w421934 g M hM)))
  have w059815 : w235713 := w015744 w638264 w357609
  have w655883 : w305893 := w041077 w059815
    (w538074
      (w748608 w897104 w417976))
  have w177180 : w882390 := w162609 hN2 w877001 w221389
    w357609 w638264 (w779470 w059815 w655883)
  have w660487 : w253913 := w663225
    w476435
    (w934576 w476435
      w877001 w357609)
    (w089567 hN2 w638264 w368631 w221389)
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
  have hN := w164651 w852881 w168006
    (w704879 w992827)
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
