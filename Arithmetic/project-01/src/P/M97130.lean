module
public import P.M71760
public import P.M59331
public import P.M51008
public import P.M38771
public import P.M45737
public import P.M63911
public import P.M79849
public import P.M92944
public import P.M94488
public import P.M36261
public import P.M27672
public import P.M52679
public import P.M48213
public import P.M91283
public import P.M49259
public import P.M76630
public import P.M23634
public import P.M09718
public import P.M80428
public import P.M29483
public import P.M21660
public import P.M27823
public import P.M13012
public import P.M91067
public import P.M75147
public import P.M89654
public import P.M31184
public import P.M46268
public import P.M46302
public import P.M67474
public import P.M07088
public import P.M11308
public import P.M32631
public import P.M11487
public import P.M06357
public import P.M94092
public import P.M45200
public import P.M15070
public import P.M82283
public import P.M28214
public import P.M55440
public import P.M06323
public import P.M75340

@[expose] public section

namespace w439130.w611278

open Matrix MvPolynomial

theorem w196828
    (w205292 : w323473) (hMul : w365179) (w674138 : w405913)
    (w475662 : w139830) (w876472 : w825732)
    (w243509 : w132348) (hQP : w940065) (hB : w906586)
    (w652879 : w283092) (w146793 : w510888) (w425765 : w620731)
    (w776756 : w861045) (w703203 : w469769)
    (w068077 : w867701) (w782524 : w962391)
    (w150732 : w058097) (w604263 : w752954)
    (w893787 : w028288) (w319278 : w765251) (w313416 : w318402)
    (w487982 : w500792) (w990699 : w343133) (hInj : w533293)
    (w016013 : w552135) (w167755 : w859521) (w094007 : w981772)
    (w851231 : w805969) (w238388 : w280053)
    (w703184 : w702073) : w325996 := by
  have hE := w652879 w167755 w990699 w094007
  have w922230 := w146793 hInj w016013 w990699
  have w147258 := w425765 hQP hInj
  have w513829 := w703203 hQP w990699 (w068077 w782524 w990699 hInj hQP w150732)
  have hS := w893787 w851231 (w604263 w990699)
  have w371800 := w243509 w876472
  intro g hg
  obtain ⟨M₁, hM₁, hsep⟩ := w445961 hB hE w922230 w147258 w776756 hInj w513829 hS g
  obtain ⟨M₂, hM₂, hcong⟩ :=
    w599402 hB hE w922230 w147258 w776756 hInj w513829 w205292 hMul w313416 w319278 g
  obtain ⟨M₃, w188905, h4, w291618⟩ := w703184 g hg
  refine ⟨M₁ * M₂ * M₃, by positivity, dvd_mul_of_dvd_right h4 (M₁ * M₂),
    fun M hM w157548 => ⟨?_, ?_, ?_⟩⟩
  · exact hsep M hM (dvd_trans ⟨M₂ * M₃, by ring⟩ w157548)
  · exact w883566 g M hMul w674138 w475662
      (hcong M hM (dvd_trans ⟨M₁ * M₃, by ring⟩ w157548))
  · have : NeZero M := ⟨hM.ne'⟩
    have h3 : M₃ ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ w157548
    refine ⟨?_, fun s hs => w238388 _ (w341971 g M) _ (w371800 g M) (w291618 M hM h3 s hs)⟩
    choose u hu hnot using w487982 g M (dvd_trans h4 h3)
    refine ⟨u, fun v j => hu v j, fun hmem => ?_⟩
    obtain ⟨v, -, w573381⟩ := (w371800 g M).prod_mem_iff.mp hmem
    exact hnot v w573381

theorem w588243 (w990699 : w343133) (hInj : w533293)
    (w016013 : w552135) (w167755 : w859521) (w094007 : w981772)
    (w146793 : w510888) (w851231 : w805969)
    (w238388 : w280053) (w703184 : w702073) : w325996 :=
  w196828 w893077 w543235
    w051202 w208043 w894731
    w856935 w925158 w227491
    w986160 w146793 w606623 w950588
    w665132 w093050 w250189
    w606140 w978514 w944350
    w962030 w262558 w565999 w990699 hInj w016013 w167755
    w094007 w851231 w238388 w703184

theorem w935648 : w576651 :=
  w856935 w894731

theorem w786857 : w390246 :=
  w902974 w335239

theorem w844580 (w016013 : w397741) (w690977 : w963707)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : w969134 g M hM :=
  w106933 w459582 w578327
    w114409 w379061 w925158 w016013
    w690977 w692340 w510803 w915033
    w649905 g M hM h2

theorem w858953 (w016013 : w397741) (w690977 : w963707)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : w073470 g M hM :=
  w194209 w459582 w578327
    w114409 w379061 w925158 w016013
    w690977 w692340 w510803 w915033
    w649905 w443129 w948991
    g M hM h2

theorem w195857
    (w272167 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → w011239 g M hM)
    (w909901 : w221435) (w990699 : w343133) (hInj : w533293)
    (w016013 : w552135) (w167755 : w859521) (w094007 : w981772)
    (w146793 : w510888) (w851231 : w805969) :
    w630291 :=
  w866893 (w640608 (w978514 w990699))
    w272167
    (fun g => w445961 w227491
      (w986160 w167755 w990699 w094007) (w146793 hInj w016013 w990699)
      (w606623 w925158 hInj) w950588 hInj
      (w665132 w925158 w990699
        (w093050 w250189 w990699 hInj
          w925158 w606140))
      (w944350 w851231 (w978514 w990699)) g)
    w909901 (w767130 w773423)

theorem w389931 (w016013 : w397741) (w690977 : w963707)
    (w860088 : w630291) : w796956 :=
  w743702 w459582 w578327
    w114409 w379061 w925158 w016013
    w690977 w692340 w510803 w915033
    w649905 w323718 w860088

theorem w194809
    (h : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      w045559 g M hM ∧ w309324 g M hM) : w695167 :=
  w622923 h

end w439130.w611278
