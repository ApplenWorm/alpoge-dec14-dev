import P.M39044
import P.M35560
import P.M58974
import P.M13112
import P.M12013
import P.M62446
import P.M25019
import P.M99352
import P.M55912

namespace w439130.v274497
open Polynomial w439130.One w439130.v262029.w988133.v625783

private theorem w959777 (hU : w086557) (hT : w477578) (hN : w957166) (hP : w312774)
    (hC : w317294) (h₂ : w683398) (h₃ : w568621) (hS : w986796) : w913689 := by
  intro w784561 hSp hB L _ _ _ w d n q N ρ g x hn hg w795580 hx hx0 hsym hq w877104 hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp w784561 hU) h₂ h₃
  have base : w723127 w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, w723127 w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg w795580 (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem w884220 : w913689 :=
  w959777 w602157 w211738 w439981 w383719 w559890 w759108 w973694 w930935

end w439130.v274497
