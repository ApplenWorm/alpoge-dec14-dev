import P.M75767

namespace w439130.w843849

def w985652 : Prop :=
  w706154 → Integral

def w593762 : Prop :=
  w733592.w665913 → w905710

def w961372 : Prop :=
  w301457 → w905710 → w626559

def w630122 : Prop :=
  Integral → w626559 → w807813

def w899844 : Prop :=
  w733592.w583400 → v761457

def w112664 : Prop :=
  w181357 → v717320 → w259317 → v761457 → w971331

def w988988 : Prop :=
  w733592.v893284 → w570118

def w147819 : Prop :=
  w733592.v719383 → w733592.v893284 → w570118 → w768047

def w090725 : Prop :=
  w733592.v893284 → w542005 → w763646 → v761457 → w971331 → w768047 → w305318 → w514632

def w311103 : Prop :=
  w706154 → w955974

def w935498 : Prop :=
  w181357 → v717320 → w259317 → v624580

def w434243 : Prop :=
  w733592.v719383 → w733592.v893284 → w181357 → v761457 → w667881

def w877027 : Prop :=
  w181357 → w763646 → w514632 → w955974 → w754080 → v624580 → w667881 → v121160

structure w836271 : Prop where
  w818986 : w706154
  integral : w985652
  w274324 : w301457
  w517231 : w593762
  w908877 : w961372
  w031708 : w630122
  w143872 : w181357
  radical : v717320
  w944475 : w259317
  w231400 : w542005
  w978099 : w763646
  w595605 : w899844
  w324735 : w112664
  w115351 : w988988
  vertical : w147819
  w041085 : w305318
  w809793 : w090725
  w192917 : w311103
  w286811 : w754080
  multiplicity : w935498
  w352313 : w434243
  w808975 : w877027

theorem w333453 (s : w836271)
    (w297123 : w733592.w665913)
    (w785602 : w733592.w583400)
    (localFrame : w733592.v893284)
    (evaluation : w733592.v719383) :
    Integral ∧ v121160 ∧ w626559 ∧ w807813 := by
  have w818986 : w706154 :=
    s.w818986
  have integral : Integral :=
    s.integral w818986
  have w274324 : w301457 :=
    s.w274324
  have w517231 : w905710 :=
    s.w517231 w297123
  have w908877 : w626559 :=
    s.w908877 w274324 w517231
  have w031708 : w807813 :=
    s.w031708 integral w908877
  have w143872 : w181357 :=
    s.w143872
  have radical : v717320 :=
    s.radical
  have w944475 : w259317 :=
    s.w944475
  have w231400 : w542005 :=
    s.w231400
  have w978099 : w763646 :=
    s.w978099
  have w595605 : v761457 :=
    s.w595605 w785602
  have w324735 : w971331 :=
    s.w324735 w143872 radical w944475 w595605
  have w115351 : w570118 :=
    s.w115351 localFrame
  have vertical : w768047 :=
    s.vertical evaluation localFrame w115351
  have w041085 : w305318 :=
    s.w041085
  have w809793 : w514632 :=
    s.w809793 localFrame w231400 w978099 w595605 w324735 vertical w041085
  have w192917 : w955974 :=
    s.w192917 w818986
  have w286811 : w754080 :=
    s.w286811
  have multiplicity : v624580 :=
    s.multiplicity w143872 radical w944475
  have w352313 : w667881 :=
    s.w352313 evaluation localFrame w143872 w595605
  have w808975 : v121160 :=
    s.w808975 w143872 w978099 w809793 w192917 w286811 multiplicity w352313
  exact ⟨integral, w808975, w908877, w031708⟩

end w439130.w843849
