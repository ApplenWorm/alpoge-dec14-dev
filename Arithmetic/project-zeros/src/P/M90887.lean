module

public import P.M85788
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M93186

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w501263 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : v364617 p (w868153 U) lam) (ι : ℕ ↪ ℕ) (h : w354531) {a : w617383 p m} (ha : w820074 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.w966821 (w868153 U) lam ι (v642264 a j) = S.G (w868153 U) (m + 1) j (w205776 h (w357546 ι a)) := by
  rw [S.w530185 (w616680 a j), S.w930692 ok.pf ha hj, (S.w907751 ok.pf hj).eqv h _ (w308142 ha)]

theorem w798620 : w854879 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj w573381
  rw [w501263 S ok ι h ha hj, w573381]
  exact ((one_smul _ _).symm.trans (w501263 S ok ι 1 ha' hj)).symm

end w920300.w296662.w565755.v084879
