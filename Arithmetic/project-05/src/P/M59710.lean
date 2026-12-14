module
public import P.M83163
public import P.M86146
public import P.M14481
public import P.M98618
public import P.M25039
public import P.M59353
public import P.M01963
public import P.M84251
public import P.M56238
public import P.M56518

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

theorem w500595 {K : ℕ → ℕ} {κ C : ℕ} (hK : w320756 K)
    (hN : w729694 4 κ C) : w155053 (w236745 (K 0) κ C) :=
  w015228 w945717 w971595 w732769
    w771540 w848842 w284162 w418141 hK hN

theorem w596241 {K : ℕ → ℕ} {κ C : ℕ} (hK : w320756 K)
    (hN : w729694 4 κ C) : w439130.w409989.w648448 :=
  ⟨_, w500595 hK hN⟩

theorem w497861 :
    Computable fun p : ℕ × ℕ × ℕ => w236745 p.1 p.2.1 p.2.2 :=
  w997757

end w439130.w409989.w451509
