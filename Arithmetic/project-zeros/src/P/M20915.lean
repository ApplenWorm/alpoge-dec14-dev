module
public import P.M08298
public import P.M48366
import P.M13521
import P.M94734
import P.M26407
import P.M71103
import P.M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

def w293271 {Γ : Type} [Fintype Γ] {V : w131897 → Γ} (hV : w369767 V) {u : w.A.M.F} (hu : v050344 V u)
    (hm : u.v463997 = 0) : w889322 w Γ where
  Y := w963006 V u
  eqv := (w621449 hV hu).1
  mean := fun E hE => by
    obtain ⟨g, rfl⟩ := w369767.conj hV hE
    rw [w470654 hu g, (w099116 (W := w.A.tow058570) g u).2]
    exact hm
  fix := fun E hE => (w621449 hV hu).1.v062926 hE

theorem w335172 {u s v : w.A.M.F}
    (h : ∀ t : ℝ≥0, 0 < t → dist s (t • v) ≤ dist u (t • v)) : w530770 u v ≤ w530770 s v := by
  by_contra hlt
  push_neg at hlt
  set d := w530770 u v - w530770 s v with hd
  have w579870 : 0 < d := by rw [hd]; linarith
  set t : ℝ≥0 := ⟨(w225675 u ^ 2 + 1) / (2 * d), div_nonneg (by positivity) (by linarith)⟩ with ht
  have w217079 : (0 : ℝ) < t := by simp only [ht, NNReal.coe_mk]; exact div_pos (by positivity) (by linarith)
  have h1 := h t (by exact_mod_cast w217079)
  have h2 : dist s (t • v) ^ 2 ≤ dist u (t • v) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h1 2
  rw [w903466.v758105, w903466.v758105, w903466.w659468, w903466.w659468] at h2
  have h3 : (t : ℝ) * (2 * d) = w225675 u ^ 2 + 1 := by
    show (w225675 u ^ 2 + 1) / (2 * d) * (2 * d) = _
    exact div_mul_cancel₀ _ (mul_pos two_pos w579870).ne'
  have h4 : 0 ≤ w225675 s ^ 2 := sq_nonneg _
  nlinarith

theorem w088325 {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o))
    {y₀ : w889322 w (ZMod q × ZMod q')} {y : w889322 w (ZMod q)} {w220987 : w.A.M.F} {ε ε' δ : ℝ}
    (hmid : dist ((v815277 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o)) w220987 ≤ ε)
    (hy : ∀ v : w.A.M.F, v050344 Z v → v.v463997 = 0 → w530770 w220987 v ≤ w530770 (y.Y Z) v + ε' * w225675 v)
    (hxl : w225675 (y.Y Z) ^ 2 - δ ≤ w530770 (y₀.Y fun o => (Z o, X' o)) (y.Y Z)) :
    dist (w831599 Z (y₀.Y fun o => (Z o, X' o))) (y.Y Z) ^ 2 ≤
      (ε + ε') * w225675 (w831599 Z (y₀.Y fun o => (Z o, X' o))) + δ := by
  set V : w131897 → ZMod q × ZMod q' := fun o => (Z o, X' o) with w885043
  have hV : w369767 V := w437781
  have hp3 := w250976.mp (show w369767 (v908891 Z X') from w437781)
  have w512847 : w369767 Z := hp3.1
  have hI : Indep Z X' := hp3.2.2
  set x := y₀.Y V with w099048
  set m := w831599 Z x with w358442
  set l := y.Y Z with w004168
  have hx0 : x.v463997 = 0 := y₀.mean V hV
  have hp := w304560 (w140289 Z).1 (w140289 Z).2 x
  have w677183 : v050344 Z m := hp.1
  have hm0 : m.v463997 = 0 := v155653.w457976 (W := w.A.tow058570) Z hx0
  have w672429 : v050344 Z l := y.fix Z w512847
  have hxm : w530770 x m = w225675 m ^ 2 := hp.2.1
  have w730879 : w530770 x l ≤ w530770 m l := hp.2.2.1 l w672429
  have w455733 : v050344 V m := w677183.mono (fun ω ω' e => congrArg Prod.fst e)
  have htV : ∀ t : ℝ≥0, v050344 V (t • m) := fun t => (w140289 V).1.smul t _ w455733
  have htm : ∀ t : ℝ≥0, (t • m).v463997 = 0 := fun t => by rw [w560912.w064075, hm0, mul_zero]
  have hinj : Function.Injective fun a : ZMod q × ZMod q' => (a.1, a.2) := fun a b e => by
    simpa using e
  have w706453 : ∀ t : ℝ≥0, (w293271 hV (htV t) (htm t)).Y V = t • m := fun t =>
    (w621449 hV (htV t)).2
  have w624991 : ∀ t : ℝ≥0, (v815277 2 Prod.fst Prod.snd (w293271 hV (htV t) (htm t))).Y V = t • m := by
    intro t
    refine (w725601 2 hinj (w293271 hV (htV t) (htm t)) V hV hI
      ((w140289 Z).1.smul t _ w677183) ((w140289 X').1.zero) (htm t) w133885 ?_).trans (w706453 t)
    rw [w706453 t, w903466.w360789]
  have w968821 : ∀ t : ℝ≥0, dist ((v815277 2 Prod.fst Prod.snd y₀).Y V) (t • m) ≤ dist x (t • m) := by
    intro t
    have key : dist ((v815277 2 Prod.fst Prod.snd y₀).Y V)
        ((v815277 2 Prod.fst Prod.snd (w293271 hV (htV t) (htm t))).Y V) ≤
        dist x ((w293271 hV (htV t) (htm t)).Y V) := by
      show dist (v036057 w.A.tow058570 2 ((w062687 2 Prod.snd (w062687 2 Prod.fst y₀)).Y V))
        (v036057 w.A.tow058570 2 ((w062687 2 Prod.snd (w062687 2 Prod.fst (w293271 hV (htV t) (htm t)))).Y V)) ≤ _
      refine (w538842 (((w062687 2 Prod.snd (w062687 2 Prod.fst y₀)).fix V hV).w982659 hV.1)
        (((w062687 2 Prod.snd (w062687 2 Prod.fst (w293271 hV (htV t) (htm t)))).fix V hV).w982659 hV.1) 2).trans ?_
      show dist ((x ⊞₂ _) ⊞₂ _) (((w293271 hV (htV t) (htm t)).Y V ⊞₂ _) ⊞₂ _) ≤ _
      refine (w903466.w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (w903466.w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
    rwa [w624991 t, w706453 t] at key
  have w387345 : w530770 x m ≤ w530770 ((v815277 2 Prod.fst Prod.snd y₀).Y V) m :=
    w335172 (fun t _ => w968821 t)
  have hlip : w530770 m ((v815277 2 Prod.fst Prod.snd y₀).Y V) - w530770 m w220987 ≤
      w225675 m * dist ((v815277 2 Prod.fst Prod.snd y₀).Y V) w220987 := w903466.w000746 _ _ _
  have w760735 : w225675 m * dist ((v815277 2 Prod.fst Prod.snd y₀).Y V) w220987 ≤ w225675 m * ε :=
    mul_le_mul_of_nonneg_left hmid (w903466.w603083 m)
  have w167360 : w530770 w220987 m ≤ w530770 l m + ε' * w225675 m := hy m w677183 hm0
  have hd := w903466.v758105 m l
  rw [w903466.w044525 m ((v815277 2 Prod.fst Prod.snd y₀).Y V), w903466.w044525 m w220987] at hlip
  rw [w903466.w044525 l m] at w167360
  nlinarith

end w920300.v193216.w523470.w405892
