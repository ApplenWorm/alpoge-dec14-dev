import P.M50633
import P.M77431
import P.M50862
import P.M75215
import P.M27779
import P.M57225
import P.M05744

set_option autoImplicit false
namespace w399838.w693945
open w581521 w248003 w209888
theorem w072132 : w385604 := fun lv w924829 w485162 _ _ _ _ p r w410163 S x rk ty => by
  have ne := w682172.w073731
  have w378702 := w702524; have w953442 := B.w953442; have w665164 := B.w665164; have w408590 := w340206; have mk := w666213; have w929797 := w669914
  have := w929203; have := w248003.A.w422617; have := w248003.A.w176001; have := w248003.A.w628094; have := w248003.A.w512063; have := w971503.w767095; have := w119390.w214344; have log := w302044
  have w322294 := w608183.w119390.w075365; have := w072630
  have : w090718 := w475006 w408590
  have w481204 : w775030 := by apply w431272 <;> with_reducible assumption
  have gen : w802107 := by apply w240160 <;> with_reducible assumption
  have ta : w878625 := by apply w116567.v833724 <;> with_reducible assumption
  have w883369 : w248003.w792789 := by apply w971503.w883369 <;> with_reducible assumption
  have w646542 : w463601 := by apply w971503.w011104 <;> with_reducible assumption
  have w174216 : w387882 := by apply w971503.w141985 <;> with_reducible assumption
  have w083718 : w970650 := by apply w172155.w009074 <;> with_reducible assumption
  have w557745 : w430145 := by apply w300739.w699507 <;> with_reducible assumption
  have ch : ∀ {R}, w693945.v523025 R → ∃ c ≤ A 9 R, w024799 c := fun a => w536279 a.1 a.2.1 p a.2.2 r
  have w187845 : ∀ {D U₀ R}, w693945.v523025 R → w616840 S D U₀ R → ∃ c ≤ A 80 R, w300103 S D c := fun a i => w384715 (E.w032595.w841155 a.1 S _ i.w457948.2)
  have w517237 : ∀ {D U₀ R}, w616840 S D U₀ R → ∃ c ≤ A 9 R, ∃ n ≤ A 9 R, w020244 S D c n := fun i => i.w444202.imp fun _ h => ⟨v381367 h.1, w702372 h.2⟩
  have pl : ∀ {D U₀ D' w804857 R}, w693945.v523025 R → w616840 S D U₀ R → w616840 S D' w804857 R → ∃ c ≤ A 80 R, w394579 S D D' c := fun a i i' =>
    v687841 (B.w000283 (w641148 a.1) (ch a) w378702 ne w408590 log w929797 (v381367 i.sz.1) (v381367 i'.sz.1) (w517237 i) (w517237 i'))
  have w597550 : ∀ {D U₀ R}, w693945.v523025 R → w616840 S D U₀ R → ∃ N ≤ A 80 R, ∃ ζ, w123946 (A 80 R) ζ ∧ ∃ c ≤ A 80 R, w288116 S D U₀ c N ζ := fun a i => by
    have : E.w722121 → w108477 := fun _ => (ch a).imp fun _ h => h.2
    obtain ⟨r₀, b, _, r2, w774495, ⟨c, c', b', ζ, z, w265582⟩, -⟩ := i.w265582
    exact ⟨r₀, v381367 b, ζ, w658188 z (v381367 le_rfl), v687841 (B.w514573 (w641148 (j := 15) a.1) w485162 w119390.w399620 w408590 log w929797 w665164 w481204 w646542
      (by apply B.w623892 <;> with_reducible assumption) x rk i.w996693 r2 w774495 (v381367 b') w265582 (w384715 (E.w032595.w736380 a.1 S _ i.w457948.1))
        (v687841 (w971503.w661744 (w641148 a.1) w929797 _ (v381367 i.sz.1) (w957665 a.1 i.sz))))⟩
  refine ⟨fun D U₀ R a i => v687841 (w529457.w530163 (w641148 a.1) w378702 mk w322294 w481204 log w924829 ty (w187845 a i) (pl a i i) (w597550 a i)
    (v687841 (w971503.w714008 (w641148 a.1) w485162 D (v381367 i.sz.1) (w957665 a.1 i.sz)))), fun D D' U₀ w804857 f R a i ⟨cr, w942729, lm, _⟩ i' hf => ?_⟩
  have c : E.w722121 → w108477 := fun _ => (ch a).imp fun _ h => h.2
  have : E.w722121 → w140276 := fun h => w534253.w126380 w929203 (c h) w378702 w953442
  have st : w172155.N.w951947 S := by apply w172155.N.w938558 <;> with_reducible assumption
  obtain ⟨r₀, b, _, r2, w774495, -, w265582⟩ := i.w265582
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', b', w265582⟩ := w265582 ⟨by_contra fun e => d.cut.w996675.1.1 (funext fun i => absurd i.pos e), d.cut.w996675.1.2⟩
  have w221899 : w814828.v817012 D.n ≤ A 4 R := v665522 a.1 (w249014 a.1 (w857491 a.1 (w693945.ad a.1 (v381367 i.sz.1) (w220534 a.1 (by decide))) (v381367 i.sz.1))) (w249014 a.1 (v381367 i.sz.1))
  have t := w116567.w779517 a.1 D i.sz lm
  exact v687841 (w529457.w348483 (w641148 a.1) w378702 mk w322294 (st x.ar.2.1 rk ty) (w187845 a i) (w187845 a i') (pl a i i') (w597550 a i) (w597550 a i') (v381367 b)
    (v687841 (w529457.w555910 (w641148 a.1) w174216 w876390 log w378702 w481204 w322294 ty (w756071 a.1 w924829 w485162 w481204 D w942729) (v381367 b) r2 w774495 (v381367 b') w265582))
    (v687841 (w172155.w353982 (w641148 (j := 41) a.1) (w384715 (ch a)) w378702 w953442 w408590 w083718 w665164 gen w481204 w072630 w883369 w248003.A.w176001 S ty (v381367 hf) D (v381367 i.sz.1)
      (v687841 (w300739.w314444 (w641148 (j := 29) a.1) w557745 w665164 gen w481204 S x.ar.2.2.2.2.2.2.2 ty D (v381367 i.sz.1) (up (w957665 a.1 i.sz)) (w384715 t)
        (v687841 (w842497 (w641148 (j := 15) a.1) D (v381367 i.sz.1) (up w221899) (v687841 (w410163 _ _ (w641148 (j := 6) a.1) (v665522 a.1 (w693945.ad a.1 w221899 (w220534 a.1 (by decide)))
          (w693945.ad a.1 (w693945.ad a.1 (w220534 a.1 (by decide)) (v381367 i.sz.1)) (v381367 i.sz.1))))))))) (w384715 t)))
    (w529457.w867120 lv w485162 w971503.w305675 w633122 w665164 log w929203 ta w883369 w481204 gen w322294 x.w265582.2.2.2.2.1 ty D' D _))
end w399838.w693945
