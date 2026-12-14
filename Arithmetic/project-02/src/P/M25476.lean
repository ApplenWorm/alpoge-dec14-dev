import P.M15392

open w439130.w633140

namespace w439130.w691679

def w595859 : Prop := w337106 → w710782

def w003503 : Prop := w337106 → w710782 → v818345 → w075460

def w069302 : Prop := v329938 → Dual

def w513016 : Prop := w521420 → w957607

def w193216 : Prop := w957607 → w413583

def w095262 : Prop := v342224 → v834387 → v078511

def w265860 : Prop := v342224 → w521420 → w957607 → w893653 → v265048 → v078511 → w507421

def w959243 : Prop := v086179 → v342224 → w568348 → Dual → w893653 → w413583 → w507421 → v992012

def w644813 : Prop := w146929 → w189488

def w916577 : Prop := w161533 → v307980 → w189488 → w848916 → w815477

def w109180 : Prop := w189488 → w340325

def w506598 : Prop := w189488 → w816080 → w340325 → v601116

def w507169 : Prop := w893653 → w189488 → w340325 → w014135

def w519960 : Prop := w957607 → w189488 → v468567

def w085896 : Prop := w075460 → v575130 → w957607 → w189488 → w816080 → w848916 → w815477 → w340325
    → v601116 → w014135 → v468567 → w987914

def w508636 : Prop := w824050 → w521420 → Dual → v652689 → v651840 → w271448 → w429500 → v556251 → w754510

def w763101 : Prop := w824050 → w521420 → Dual → v652689 → v651840 → v375591 → w993777 → w754510 → v224389

def w035963 : Prop := w824050 → w521420 → Dual → w592728

def w428396 : Prop := w521420 → w993777 → v224389 → w592728 → w265516

def w041649 : Prop := w521420 → v224389 → w592728 → w101886

def w234595 : Prop := w615998 → w143029 → w828675 → w101886 → w934115 → w012717

def w856184 : Prop := w925924 → w824050 → w615998 → w953299 → w952401 → w101886 →
    w934115 → w750062

structure w771794 : Prop where
  monomial : v086179
  equations : w161533
  differentials : v329938
  parameters : w925924
  trdeg : w824050
  centre : w615998
  discrete : v342224
  w044104 : w568348
  dependent : v834387
  w553900 : w146929
  w345302 : w143029
  w361512 : w953299
  w341147 : w828675
  w904099 : w952401

structure w836271 : Prop where
  w824300 : w337106
  parts : w595859
  change : v818345
  w821576 : w003503
  partition : v575130
  implicit : v307980
  w130779 : w521420
  dual : w069302
  w561428 : w513016
  w448161 : w893653
  transport : v652689
  extend : v651840
  embed : w271448
  w379750 : w429500
  w454885 : w193216
  split : v265048
  residueField : w095262
  residue : w265860
  bounded : w959243
  w225687 : w644813
  scale : w816080
  w437219 : w848916
  w151989 : w916577
  w252018 : w109180
  transition : w506598
  w494150 : w507169
  overlap : w519960
  w825230 : w085896
  w329719 : w508636
  root : v375591
  w523123 : w993777
  wedge : w763101
  decompose : w035963
  w147919 : w428396
  w024736 : w041649
  w402511 : w934115
  w206838 : w234595
  w672541 : w856184

theorem w185545 (bounded : v992012) (w825230 : w987914) : v556251 := by
  have step : ∀ p, (∀ p', p = p' + 1 → w539958 p') → w539958 p := fun p ih K _ _ t c y D _ hK hn hω _ =>
    (bounded K p t c y ih hK hn hω).elim fun X hX => w825230 K X p t c y D hn hX.1 hX.2
  intro p
  induction p with
  | zero => exact step 0 fun _ h => absurd h (by omega)
  | succ p ih => exact step _ fun _ h => Nat.succ_injective h ▸ ih

theorem w333453 (i : w771794) (s : w836271) :
    w754510 ∧ w265516 ∧ w101886 ∧ w012717 ∧ w750062 := by
  have w824300 : w337106 := s.w824300
  have parts : w710782 := s.parts w824300
  have change : v818345 := s.change
  have w821576 : w075460 := s.w821576 w824300 parts change
  have partition : v575130 := s.partition
  have implicit : v307980 := s.implicit
  have w130779 : w521420 := s.w130779
  have dual : Dual := s.dual i.differentials
  have w561428 : w957607 := s.w561428 w130779
  have w448161 : w893653 := s.w448161
  have transport : v652689 := s.transport
  have extend : v651840 := s.extend
  have embed : w271448 := s.embed
  have w379750 : w429500 := s.w379750
  have w454885 : w413583 := s.w454885 w561428
  have split : v265048 := s.split
  have residueField : v078511 := s.residueField i.discrete i.dependent
  have residue : w507421 := s.residue i.discrete w130779 w561428 w448161 split residueField
  have bounded : v992012 := s.bounded i.monomial i.discrete i.w044104 dual w448161 w454885 residue
  have w225687 : w189488 := s.w225687 i.w553900
  have scale : w816080 := s.scale
  have w437219 : w848916 := s.w437219
  have w151989 : w815477 := s.w151989 i.equations implicit w225687 w437219
  have w252018 : w340325 := s.w252018 w225687
  have transition : v601116 := s.transition w225687 scale w252018
  have w494150 : w014135 := s.w494150 w448161 w225687 w252018
  have overlap : v468567 := s.overlap w561428 w225687
  have w825230 : w987914 := s.w825230 w821576 partition w561428 w225687 scale w437219 w151989 w252018
    transition w494150 overlap
  have closed : v556251 := w185545 bounded w825230
  have w329719 : w754510 := s.w329719 i.trdeg w130779 dual transport extend embed w379750 closed
  have root : v375591 := s.root
  have w523123 : w993777 := s.w523123
  have wedge : v224389 := s.wedge i.trdeg w130779 dual transport extend root w523123 w329719
  have decompose : w592728 := s.decompose i.trdeg w130779 dual
  have w147919 : w265516 := s.w147919 w130779 w523123 wedge decompose
  have w024736 : w101886 := s.w024736 w130779 wedge decompose
  have w402511 : w934115 := s.w402511
  have w206838 : w012717 := s.w206838 i.centre i.w345302 i.w341147 w024736
    w402511
  have w672541 : w750062 := s.w672541 i.parameters i.trdeg i.centre i.w361512
    i.w904099 w024736 w402511
  exact ⟨w329719, w147919, w024736, w206838, w672541⟩

end w439130.w691679
