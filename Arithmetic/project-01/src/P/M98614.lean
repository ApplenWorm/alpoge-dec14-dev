module
public import P.M72106
public import P.M80928
public import P.M87985
public import P.M67017
public import P.M04852
public import P.M38666
public import P.M93846
public import P.M53568
public import P.M76570
public import P.M57321
public import P.M73206
public import P.M19880
public import P.M94078
public import P.M57196
public import P.M69801
public import P.M40484
public import P.M29922
public import P.M51060
public import P.M21492
public import P.M46183
public import P.M91789
public import P.M22262
public import P.M66320
public import P.M63001
public import P.M56676
public import P.M41914
public import P.M92683
public import P.M29262
public import P.M82808
public import P.M71383
public import P.M15815
public import P.M66420
public import P.M85177
public import P.M16334
public import P.M11749
public import P.M32231
public import P.M15962
public import P.M36704
public import P.M48884
public import P.M12947
public import P.M29730
public import P.M08770
public import P.M84338
public import P.M67658
public import P.M99292
public import P.M59853
public import P.M02187
public import P.M95233
public import P.M28082
public import P.M40307
public import P.M05314
public import P.M62793
public import P.M44003
public import P.M97498

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w819650 : w068396 :=
  w583713 w630871 w263729
    (w090941 w517121 w197567)
    w014173 (w539959 w168090)

theorem w154766 : w572592 :=
  w295567 w521284 w400757

theorem w510211
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w762149 g M hM)
    (w364377 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w011239 g M hM)
    (hIn : w761930) (w144644 : w044007) : w812175 :=
  w386963 hNF w364377 hIn w144644 w081959
    w831660 w447517 w379301 w691043
    w230246 w886695 w630871
    w972363 w566409
    w983861 w014173
    (w738786 w630871 w263729
      w517121 w197567 w001681
      w908557)
    w166886

theorem w615547
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w762149 g M hM)
    (w364377 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w011239 g M hM)
    (hIn : w761930) (w144644 : w044007) (hNB : w882261)
    (w522713 : w646495) : w558099 :=
  w892227 (w510211 hNF w364377 hIn w144644)
    (w599275 hNB w522713 w258625)

theorem w030716
    (w364377 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w011239 g M hM)
    (hIn : w761930) (w144644 : w044007) : w039928 :=
  w508221 w364377 hIn w144644
    (w983826 w081959 w831660)
    w447517 w379301 w691043 w230246
    w972363 w566409

theorem w502653
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w762149 g M hM)
    (hIn : w761930) : w788153 :=
  w838406 (w883689 w510725
    w154766) hNF hIn w230246 w942842

theorem w703131
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w762149 g M hM)
    (w364377 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w011239 g M hM)
    (hIn : w761930) (w144644 : w044007) (hNB : w882261)
    (w522713 : w646495) (w875129 : w433135) : w672287 :=
  w911779 (w502653 hNF hIn) hNB w522713 w875129
    (w495855 (w030716 w364377 hIn w144644) w510725
      w199903 w154766 w831660
      w819650)
    w313660 w753934 w338642

theorem w969223
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w762149 g M hM)
    (w364377 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w011239 g M hM)
    (hIn : w761930) (w144644 : w044007) (hNB : w882261)
    (w522713 : w646495) (w875129 : w433135) (w908336 : w838644)
    (w736504 : w982792) (w886360 : w287970) :
    w647700 :=
  w863770 w908336 w736504 w886360 (w615547 hNF w364377 hIn w144644 hNB w522713)
    (w703131 hNF w364377 hIn w144644 hNB w522713 w875129) (w502653 hNF hIn)
    (w186106 (w030716 w364377 hIn w144644)
      w510725 w199903 w154766
      w831660 w819650)
    (w438394 w734905
      (w906558 w031090 w391756)
      w610239 w715246 w930532)
    w341339
    (w271963 w338888
      w566863 w765408)
    w221130

theorem w032875
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w762149 g M hM)
    (w364377 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → w011239 g M hM)
    (hIn : w761930) (w144644 : w044007) (hNB : w882261)
    (w522713 : w646495) (w875129 : w433135) (w908336 : w838644)
    (w736504 : w982792) (w886360 : w287970) :
    w568448 :=
  w954000 w908336 w736504 w886360 (w703131 hNF w364377 hIn w144644 hNB w522713 w875129)
    w734905
    (w271963 w338888
      w566863 w765408)
    w221130

end w439130.w611278
