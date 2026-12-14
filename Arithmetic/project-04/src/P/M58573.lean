module

public import P.M02596
public import P.M35644
import P.M68834

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace v359527
variable (Z : v359527)

theorem v113546 : w159699 w142571.v818032 Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := w560912.w013809 (L := Z.M.Sub Unit) h
  have norm : ∀ {y : w142571 v642603}, y.w892331 I → w225675 (Z.F y) ^ 2 = w142571.w401833 I y y := fun hy => by
    rw [(Z.rep.w499633 w982588 Z.model ⟨I, hy⟩).2, hy.v118927]
  rw [w530770, Z.rep.w075569 w982588 Z.model hx hx' hc, w142571.w705745 hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact w933887 (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem v440608 {m : ℕ} (c : w895936 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → w142571 v642603) (a : κ → ℝ) (h : ∀ i j, (x i j).w892331 (c.I j)) :
    w322504.w553964 (M := Z.M) (⨆ i, v747052.Sub.v345744 (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      w322504.w553964 (M := Z.M) (⨆ i, v747052.Sub.v345744 (fun r => v r i)
        ((Z.F (w142571.w849374 (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → w142571 v642603 := fun o => o.elim (fun _ => .v665726) x
  have on : ∀ o j, (X o j).w892331 (c.I j) := fun o j => by
    cases o
    exacts [w142571.w413883, h _ j]
  rw [← w322504.w497050, ← w322504.w497050]
  refine Z.rep.w396083 w982588 Z.model (fun o => w142571.w849374 (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.w908295 (on o)).2) (fun o => (c.w908295 (on o)).1)
    ⟨none, c.v538153.2, c.v538153.1⟩ (fun o => ?_)
    (fun w s β hw => Z.w902800 c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.w908295 (on o)).2.v627964, ← (c.w908295 (on o)).1.v627964, c.v678537 (on o)]

def w554418 : w058570 ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.w677320 w982588 Z.model Z.gen).choose
  w610832 := (Z.rep.w677320 w982588 Z.model Z.gen).choose_spec.1
  w844495 g x a h := (Z.rep.w677320 w982588 Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.v113546
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.w414092 w982588 Z.model hx hξ
  add := Z.add
  lift := Z.lift
  w453896 := Z.w453896
  power := Z.v440608

end v359527

end w357961
