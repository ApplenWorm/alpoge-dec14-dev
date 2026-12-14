module

public import P.M68071
public import P.M28661
public import P.M04735
public import P.M19271
public import P.M89781
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.v542217

open w357961 w357961.w080701 w903466 v767560

variable (A : v746865) {Γ Δ Θ : Type}

theorem w775251 {U : w131897 → Γ} {V : w131897 → Δ} {Z : w131897 → Θ} (hU : Loc U) (hV : Loc V) (w512847 : Loc Z)
    (hUV : Indep U V) (w809685 : Indep (v908891 Z U) V) {a x : A.M.F} (ha : a.v463997 = 0) (hxm : x.v463997 = 0) (hx : v050344 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (w681963 : 0 ≤ e') (w107961 : H U ≤ T) (w760078 : H V ≤ T)
    (hd : dist (a ⊞₂ w851296 A.tow058570 V) (x ⊞₂ w851296 A.tow058570 V) ≤ e) (w286148 : w530770 a (w851296 A.tow058570 (v908891 U V)) ≤ e')
    (w800715 : 0 ≤ w530770 a (w851296 A.tow058570 U) + e') :
    w530770 x (w851296 A.tow058570 U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  exact w920300.v476208.w775251 A.tow058570 hU hV w512847 hUV w809685 ha (w518011 hxm) hx hΛ w681963 w107961 w760078 hd w286148 w800715

theorem w244265 {c : w131897 → Δ} {Z : w131897 → Θ} (hc : Loc c) (w512847 : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.v463997 = 0) (hx' : x'.v463997 = 0) (hfix : v050344 Z x') {e e' T : ℝ}
    (w069535 : H c ≤ T) (hna : w225675 a ≤ 2 * Real.sqrt T) (hnx : w225675 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ w851296 A.tow058570 c) (x' ⊞₂ w851296 A.tow058570 c) ≤ e) (hn : |w225675 a ^ 2 - w225675 x' ^ 2| ≤ e') :
    |w530770 a (w851296 A.tow058570 c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  exact w920300.v476208.w244265 A.tow058570 hc w512847 hZc ha hx' (w518011 hx') hfix w069535 hna hnx hd hn

theorem w191884 {c : w131897 → Δ} {Z : w131897 → Θ} (hc : Loc c) (w512847 : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.v463997 = 0) (hx' : x'.v463997 = 0) (hfix : v050344 Z x') {e e' T : ℝ}
    (w069535 : H c ≤ T) (hna : w225675 a ≤ 2 * Real.sqrt T) (hnx : w225675 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ w851296 A.tow058570 c) (x' ⊞₂ w851296 A.tow058570 c) ≤ e) (hn : |w225675 a ^ 2 - w225675 x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • w851296 A.tow058570 c) (x' ⊞₂ ρ • w851296 A.tow058570 c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  exact w920300.v476208.w191884 A.tow058570 hc w512847 hZc ha hx' (w518011 hx') hfix w069535 hna hnx hd hn hρ

theorem w447736 {X : w131897 → Γ} {c : w131897 → Δ} (hX : Loc X) (hc : Loc c) (w327966 : Indep X c)
    {x x' : A.M.F} (hxm : x.v463997 = 0) (w131043 : x'.v463997 = 0) (hx : v050344 X x) (hx' : v050344 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • w851296 A.tow058570 c) (x' ⊞₂ ρ • w851296 A.tow058570 c) = dist x x' := by
  exact w920300.v476208.w447736 A.tow058570 hX hc w327966 (w518011 hxm) (w518011 w131043)
    (w518011 (by rw [w560912.w115079, hxm, w131043, add_zero])) hx hx' ρ

theorem w512242 {X : w131897 → Γ} {c : w131897 → Δ} (hX : Loc X) (hc : Loc c) (w327966 : Indep X c)
    {x : A.M.F} (hxm : x.v463997 = 0) (hx : v050344 X x) (ρ : ℝ≥0) :
    w831599 X (x ⊞₂ ρ • w851296 A.tow058570 c) = x := by
  exact w920300.v476208.w512242 A.tow058570 hX hc w327966 (w518011 hxm) hx ρ

end w920300.v476208.v542217
