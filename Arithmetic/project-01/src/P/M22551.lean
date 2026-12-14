import P.M60106
import P.M54505
import P.M56307

namespace w439130.w949381.w391179

theorem w209876 (a : ℕ) (h : w846084.w158538 w846084.w892680) : @w171972 (w337545 a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (w846084.w892680 d n M) (w424983 d n M) with hle | hle
  · simpa only [v074912.w623496, min_eq_left hle] using h d n M
  · simpa only [v074912.w623496, min_eq_right hle] using v799816 d n M

theorem w711865 (h : w110772) : v599322.w035431 := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := w337545 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine w939518 (w209876 a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (w534253 ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end w439130.w949381.w391179
