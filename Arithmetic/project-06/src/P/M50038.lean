module
public import P.M31523
public import P.M67838
public import P.M86713

@[expose] public section

namespace w439130.V.w121505
open w439130.V.w564828 w439130.V.w214750.v126221

structure w997902 : Prop where
  w683356 : v131027.w110534
  short : w503090
  bracket : w476389
  w215121 : w312441
  w543663 : w866641
  ext : w850248.w469660
  closure : v651840.w995348
  lift : w030355
  cut : w738751
  w522146 : v817492.w575420
  parameters : ∀ a, v817492.w737740 a (v817492.w522146 a)^[81]
  factor : ∀ a, v817492.w925430 a (v817492.w522146 a)^[81]
  w208618 : One.w885023

structure w275622 : Prop where
  w956106 : w638648
  w496485 : w357287
  w896319 : w253994
  w458561 : w183569
  w849089 : w627491
  w045436 : w948294
  w197015 : w283703
  w658437 : w586832

structure w234610 : Prop where
  w634033 : w712465
  w469269 : w356709
  w972792 : w862270
  w904379 : w917769
  w821777 : w277993
  w523646 : w856814
  w855185 : w049374
  w897299 : w125875
  w630766 : w833434
  w785409 : w157621
  w055323 : w716025
  w773604 : w144575

structure w056485 : Prop where
  w141497 : w643112
  w119674 : w846420
  w513984 : w034838
  w866275 : w433000
  w803246 : w449852
  w408485 : w939646
  w477287 : w067605
  w529924 : w413019
  w503341 : w315883
  leadingTerm : w997846
  w467938 : w090816
  w366432 : w675299
  w998310 : w671841
  w600029 : w397723
  w261725 : w845367
  w809145 : w457334
  w031990 : w221718
  w980968 : w490839

structure w609040 : Prop where
  w665961 : w185718
  w998847 : w801586
  w664833 : w929608
  w083583 : w382028
  w795308 : w003821
  w492138 : w679791
  w933452 : w797420
  w954445 : w695003
  w718130 : w689602
  w468530 : w407811

structure w821600 : Prop where
  w780440 : w147977
  w046830 : w272880
  w570543 : w339528
  w537470 : w864908
  w406738 : w049129
  w615564 : w232270
  w131198 : w967228
  w953024 : w443164
  w018178 : w188597
  w482939 : w714467

structure v483322 : Prop where
  ball : w638648
  etale : w904424
  sized : w395949
  reg : w311652
  linear : w573378
  dependent : v834387
  w399135 : w215011
  bound : w836953
  above : w768274
  adjoin : v258121
  extension : w716025
  lift : w882967
  mult : w967228
  basis : w237312

theorem w818269 (k : w997902) (l : w275622) (g : w234610) (s : w056485) (o : w609040)
    (c : w821600) : v483322 :=
  have w464261 := l.w896319 k.w683356
  have add := l.w458561 k.w683356 l.w956106
  have dichotomy := l.w045436 k.w683356 k.short l.w956106 l.w496485
  have etale := g.w634033 k.w522146 k.parameters
  have sized := g.w469269 k.w543663 k.ext etale
  have reg := g.w972792 k.ext sized
  have linear := g.w904379 reg
  have dual := g.w821777 reg linear
  have dependent := g.w523646 k.w543663 sized reg
  have w399135 := g.w855185 k.w522146 k.factor sized
  have above := g.w630766 k.lift k.w543663 k.ext etale
  have adjoin := g.w785409 k.cut reg above
  have gate := g.w773604 k.w208618 w464261 reg linear dependent
  have roots := s.w998310 s.w141497 s.w119674 s.w467938 (s.w366432 s.w141497
    (s.w513984 s.w141497) (s.w477287 s.w803246 s.w408485) s.w529924 s.w503341
    s.leadingTerm) (s.w866275 s.w141497 s.w119674)
  have lift := s.w980968 k.closure l.w496485 reg linear dual (g.w897299 w399135) (s.w809145
    s.w600029 roots (s.w261725 s.w141497 roots)) s.w031990
  have iterates := o.w664833 reg linear
  have w025382 := o.w468530 l.w496485 reg linear dual (o.w718130 dichotomy reg iterates
    (o.w083583 reg linear (o.w998847 k.w683356 l.w496485 o.w665961) iterates)
    (o.w933452 (o.w795308 k.w683356 l.w956106) (o.w492138 k.w683356))
    (o.w954445 reg linear iterates))
  have w506135 := c.w615564 k.w683356 l.w956106 l.w496485 w464261 add (l.w197015 k.w683356 l.w956106)
    l.w658437 reg linear g.w055323 adjoin gate dual (c.w780440 reg g.w055323)
    (c.w046830 k.bracket k.w215121 reg linear) (c.w537470 k.bracket k.w683356 add
      (l.w849089 k.w683356) reg linear (c.w570543 k.w683356 l.w956106)) (c.w406738 reg dual)
  ⟨l.w956106, etale, sized, reg, linear, dependent, w399135, g.w897299 w399135, above, adjoin, g.w055323,
    lift, c.w131198, c.w482939 w464261 dichotomy reg c.w131198 w506135 (c.w018178 w464261 reg c.w131198 w025382
      (c.w953024 k.w683356 l.w956106 reg linear dual s.w600029 c.w131198 lift gate) w506135)⟩

end w439130.V.w121505
