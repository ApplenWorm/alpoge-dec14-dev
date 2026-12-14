module
public import P.M76318

@[expose] public section

namespace w387988.w703637

theorem w563740 (w728137 : w063681) (w797531 : w836877)
    (w286148 : w542336) (helim : w348957)
    (w964944 : w602761) (hprimes : w717879)
    (hbase : w312240) (w424931 : w313160) :
    w104090 := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact w424931 (helim w728137 w797531 (w286148 w728137)) (hprimes w964944) n ih

theorem w654051 (w789554 : w104090) (w728137 : w063681)
    (w797531 : w836877) (w328685 : w076152) (w432456 : w806681)
    (hdisc : w665820) (w968821 : w131102)
    (w626899 : w286532) (hmid : w332282) (w150941 : w014649)
    (w987077 : w823836) (w448920 : w271153) (w250378 : w824879)
    (hsep : w830505) (hbase : w205136) (w424931 : w074754) :
    w110338 := by
  intro C hC n
  induction n with
  | zero => exact hbase C
  | succ n ih =>
    exact w424931 C w789554
      (w626899 C hmid w150941 (w968821 C w987077 w448920 (w328685 C hC) w432456 hdisc))
      (w250378 w797531) (hsep w728137) n ih

theorem w129938 (w728137 : w063681) (w797531 : w836877)
    (w286148 : w542336) (helim : w348957)
    (w964944 : w602761) (hprimes : w717879)
    (hbase : w312240) (w424931 : w313160)
    (w328685 : w076152) (w432456 : w806681)
    (hdisc : w665820) (w968821 : w131102)
    (w626899 : w286532) (hmid : w332282) (w150941 : w014649)
    (w987077 : w823836) (w448920 : w271153) (w250378 : w824879)
    (hsep : w830505) (w839460 : w205136)
    (w084514 : w074754) (w912463 : w558360)
    (hres : w553130) (hper : w911348) (htop : w290823) :
    w103054 :=
  htop hres hper w912463
    (w654051
      (w563740 w728137 w797531 w286148 helim w964944 hprimes hbase w424931)
      w728137 w797531 w328685 w432456 hdisc w968821 w626899 hmid w150941 w987077 w448920 w250378 hsep
      w839460 w084514)

end w387988.w703637
