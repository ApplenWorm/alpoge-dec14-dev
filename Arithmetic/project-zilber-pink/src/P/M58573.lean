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
  intro I x x' hx hx' hc p q r hp hpq hq a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨h₁, h₂, h₃⟩ := w560912.w013809 (x := Z.F x) (y := Z.F x') h
  have e := v758105 (Z.F x) (Z.F x')
  rw [Z.rep.w075569 w982588 Z.model hx hx' hc, w142571.w705745 hc.1 hc.2.1] at e
  rw [(Z.rep.w499633 w982588 Z.model hx).2, hc.1.v118927] at h₁ e
  rw [(Z.rep.w499633 w982588 Z.model hx').2, hc.2.1.v118927] at h₃ e
  exact (h a b).trans (w933887 (by linarith) (by linarith) (by linarith) a b)
theorem v440608 {m : ℕ} (c : w895936 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → w142571 v642603) (a : κ → ℝ) (h : ∀ i j, (x i j).w892331 (c.I j)) :
    w322504.w553964 (M := Z.M) (⨆ i, v747052.Sub.v345744 (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      w322504.w553964 (M := Z.M) (⨆ i, v747052.Sub.v345744 (fun r => v r i)
        ((Z.F (w142571.w849374 (List.ofFn (x i)))).step (a i))) := by
  classical
  let y : Option κ → Fin m → w142571 v642603 := fun o => o.elim (fun _ => w142571.v665726) x
  have hy : ∀ o j, (y o j).w892331 (c.I j) := fun o j =>
    match o with | none => w142571.w413883 | some i => h i j
  have key := Z.rep.w396083 w982588 Z.model (fun o => w142571.w849374 (List.ofFn (y o)))
    (fun o => c.pow (y o)) (fun o => (c.w908295 (hy o)).2) (fun o => (c.w908295 (hy o)).1)
    ⟨none, c.v538153.2, c.v538153.1⟩ (fun o => by
      rw [← (c.w908295 (hy o)).2.v627964, ← (c.w908295 (hy o)).1.v627964, c.v678537 (hy o)])
    (fun v' o β w573381 => Z.w902800 c v' (fun i => y (o i)) β w573381 fun i j => hy _ _) v some a
  simp only [v747052.Sub.v814383, Finset.sup_univ_eq_iSup] at key
  exact key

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
