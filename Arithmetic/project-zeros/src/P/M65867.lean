module

public import P.M19375

@[expose] public section


open scoped NNReal
noncomputable section
namespace w357961.w903466
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {n n' m m' x y : X}

private theorem w733028 (hn : n ⊞₂ n' = 0) (w733626 : w478944 n n' x) (ny : w478944 n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [w661912 (x ⊞₂ n) y, ← w478944.v084743 hn ny w733626, w661912 y x]

theorem w478944.w593003 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (w733626 : w478944 n n' x) (ny : w478944 n n' y)
    (w382937 : w478944 m m' x) (my : w478944 m m' y) (w544947 : w478944 m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← w478944.v084743 hm (w478944.box hm w382937 w544947) my, w733028 hn w733626 ny,
    w478944.v084743 hm (w478944.box hm w382937 my) w544947]

theorem w478944.w865593 (hn : n ⊞₂ n' = 0) (w733626 : w478944 n n' x) (ny : w478944 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [w661912]
  have w153357 : w478944 n' n n := (w216329 hn).symm
  rw [← w478944.v084743 hn' (w478944.box hn' w733626.symm w153357) ny.symm, w733028 hn w733626 ny,
    w478944.v193183 hn (w478944.box hn w733626 ny)]

theorem w478944.w867396 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (w733626 : w478944 n n' x) (ny : w478944 n n' y)
    (nm : w478944 n n' m) (w382937 : w478944 m m' x) (my : w478944 m m' y) (w544947 : w478944 m m' n) :
    w530770 (x ⊞₂ n) (y ⊞₂ m) = w530770 x y + w530770 n y + (w530770 x m + w530770 n m) := by
  rw [w478944.w828581 hm my (w478944.box hm w382937 w544947), w044525 (x ⊞₂ n) y, w044525 (x ⊞₂ n) m,
    w478944.w828581 hn w733626 ny, w478944.w828581 hn w733626 nm, w044525 y x, w044525 y n, w044525 m x, w044525 m n]

end w357961.w903466
