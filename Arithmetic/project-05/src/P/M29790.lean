module
public import P.M80993
public import P.M27098
public import P.M79678
public import P.M30345
public import P.M64782
public import P.M80441
public import P.M76086
public import P.M77291
public import P.M36497
public import P.M17776
public import P.M39128

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989

variable {T : ℕ → ℕ → ℕ}

theorem w500388 (hT : w710278 T) : w037442 (w218176 T) :=
  w531357 hT w798115

theorem w964913 (hT : w710278 T) :
    w902561 (w898079 T) :=
  w860562 hT w798115 w966694 w905683

theorem w231327 (hT : w710278 T) :
    w305345 (w566258 T) :=
  w780359 hT w798115 w966694 w905683
    w894383 w287338 w792692

theorem w496380 (hT : w710278 T) : w736104 (w599756 T) :=
  w300609 hT w798115 w622231 w747730 w761996

theorem w922666 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => w218176 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (w898079 T) ∧ Computable₂ (w566258 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => w599756 T x.1 x.2.1 x.2.2) :=
  w542630 T hT

end w439130.w409989.w451509
