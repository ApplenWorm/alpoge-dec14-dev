import P.M17120
set_option autoImplicit false

noncomputable section
namespace w258468.w042239
open IntermediateField GT Set MvPolynomial
theorem v075571 (w162415 : w258468.w290664) : w258468.w546555 := by
  rintro le ⟨G, cG, hG⟩ ⟨G', w667526, hG'⟩
  obtain ⟨c, cc, lc, hc⟩ := v233583 le
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨⟨_, v799816 cm, fun n w hw k K _ _ _ _ z D w281695 gt tb du => ?_⟩, ⟨_, cG.comp cc, fun k L _ _ _ _ _ σ N X ξ l w130284 ge top => ?_⟩,
    ⟨_, w667526.comp cc, fun k L _ _ _ _ _ σ N X ξ l w130284 ge top W _ _ gt => w074208 fun j => ?_⟩⟩
  · have g := w162415 k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ w281695 (m n) (hm n).1
      ((hm n).2 k K w281695 (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)).le gt) w (by rwa [Fintype.card_fin])
    refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
    rintro _ ⟨a, p, b, q, rfl⟩
    exact ⟨a, b, w258468.w824401.v675756 (w803620.w106561.1 p), w258468.w824401.v675756 (w803620.w106561.1 q), rfl⟩
  · exact (encard_le_encard fun W gt => hc σ N l ξ W.val (fun _ => top.ge mem_top) gt).trans (hG k L (c σ) N X ξ (l.trans (lc σ)) (v036057 (lc σ) w130284) ge top)
  · exact hG' k L (c σ) N X ξ (l.trans (lc σ)) (v036057 (lc σ) w130284) ge top W (hc σ N l ξ j (fun _ => top.ge mem_top) gt)
end w258468.w042239
