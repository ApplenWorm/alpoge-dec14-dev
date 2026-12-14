import P.M70962
import P.M68244
import P.M62387

namespace w439130.w949381.v686540

theorem w711865 (h : w110772) : v298554.w035431 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := w705911 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine w939518 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (w534253 ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end w439130.w949381.v686540
