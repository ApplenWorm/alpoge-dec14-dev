module
public import P.M07234
public import P.M18111
public import P.M92065
public import P.M60704
public import P.M47629
public import P.M30043
public import P.M49257
public import P.M39624
public import P.M45594
public import P.M19409
public import P.M94675
public import P.M80969
public import P.M82423
public import P.M95448
public import P.M73411
public import P.M59528
public import P.M66985
public import P.M44062
public import P.M72202
public import P.M22869

@[expose] public section

namespace w387988

open w351061

theorem w730082 : w720196 :=
  w051864 w991809 w360877

theorem w062834 : w403854 :=
  w510572 w991809 w360877
    w557906 w029883 w605012
    w290725 w794098 w424549
    w819345

theorem w933039 : w555887 :=
  fun K hK ↦ w274919 _ (w062834 K hK)

theorem w226796 : w395510 :=
  w374990 w991809 w360877
    w557906 w029883 w605012
    w794098 w634108 w296481

theorem w047404 : w023990 :=
  fun K hK ↦ w398836 _ w867372 (w226796 K hK)

theorem w768705 : w412750 := fun K c hK hc ↦
  w423690 c (w531394 K) (w239225 K) hc (w062834 K hK)
    w730082 w971090.2.2.1 w971090.2.1
    (w047404 K hK)

theorem w075091 : w915849 := fun K hK ↦
  w657507 _ (w062834 K hK)
    (w694399 w065003 w130068)
    w971090 w966543

theorem w866089 (K : ℕ → ℕ) (hK : ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) :
    w615107 (w685127 (w802433 K 1)) :=
  w062834 _ (w093142 _ (w352894 K hK))

theorem w630901 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) :
    w670415 (w024755 (w802433 K 1)) :=
  w933039 _ (w093142 _ (w352894 K hK))

theorem w785953 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) :
    w018761 (w492698 (w802433 K 1)) :=
  w226796 _ (w093142 _ (w352894 K hK))

theorem w879199 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) :
    w084473 (w239225 (w802433 K 1)) :=
  w047404 _ (w093142 _ (w352894 K hK))

theorem w264798 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : w157527 c) :
    w613713 (w971499 (w802433 K 1) c) :=
  w768705 _ c (w093142 _ (w352894 K hK)) hc

theorem w846702 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) :
    w003614 (w437196 (w802433 K 1)) :=
  w075091 _ (w093142 _ (w352894 K hK))

end w387988
