module

public import P.M52442
public import P.M21139

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v249888
open w920300.w296662

theorem w012219 (mul : w924238) (congr : w516558) (w514042 : w550080) (sc : w122698)
    (fin : w357172) : w932736 := by
  intro w395860 frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (w395860 p n B (fun g => w492574 ξ g) (fun a b c hab => w514042 p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem w206347 (w117607 : w365421) (gram : w406330) (sub : w990386) (normal : w661221) (w645201 : w791816)
    (w742607 : w721124) (one : w651431) (unit : w415993) (w599068 : w821288) (w381272 : w416202) :
    w495261 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : w915736 ξ := unit lim w645201 w742607 one p W n ζ ξ κ hn hp ex rule tr
  have as : w534652 ξ ∧ w736196 ξ := w117607 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.w163620, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    w381272 lim w645201 w599068 p W n ζ ξ κ hn hp ex rule tr u⟩

end w920300.w296662.w565755.v249888
