import P.M74246
import P.M66878
import P.M82282
import P.M09622

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

private theorem w457557 {A : v746865} (g : w354531) (T : A.M.Sub Unit) :
    A.tow058570.v481252 g (w560912.v777704 T) = w560912.v777704 (w362792 A g T) := by
  refine w560912.ext (funext fun a => ?_)
  rw [A.tow058570.w372066]
  simp only [w560912.w340612]
  split_ifs <;> simp [w362792]

private theorem w656091 {A : v746865} (g : w354531) (y : A.M.F) :
    A.tow058570.v481252 g y.w219048 = (A.tow058570.v481252 g y).w219048 := by
  show A.tow058570.v481252 g (y.v933416 (-y.v463997)) =
    (A.tow058570.v481252 g y).v933416 (-(A.tow058570.v481252 g y).v463997)
  rw [A.tow058570.w136304, A.tow058570.w882102]

private theorem w955783 {A : v746865} (g : w354531) (S : A.M.Sub Unit) : w362792 A g (w362792 A g⁻¹ S) = S := by
  simp only [w362792]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem w549109 : w782520 := by
  intro w763812 A d J c w094317 eL eg q Λ p g x x' S K hS hK hp w513829 hc hx' hU hL hg
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have w962639 : w362792 A g (w362792 A g⁻¹ S) = S := w955783 g S
  have w553530 : A.v968609 (w362792 A g⁻¹ S) := hS.v089970 g⁻¹
  have w748634 := (w763812.exact.w748634 A d q p S K hS hK).2
  have w246692 := hU (S ⊔ K) (Or.inl rfl)
  have w895684 := hU (S ⊓ K) (Or.inr rfl)
  have w988597 := hL K
  have w936478 := hL (w362792 A g⁻¹ S)
  have w417123 := (w763812.exact.t1 A d q g p).2.1 _ w553530
  have w117635 := (w763812.exact.t1 A d q g Λ).2.1 _ w553530
  rw [w962639] at w417123 w117635
  have hgp : (A.pl q).w907786 (g • p) = 0 := by rw [(A.w713460 q g p).1]; exact hp
  have t2 := (w763812.exact.t2 A d q (g • p) p hgp hp).1 S
  have w740169 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, w530770 (w560912.v777704 T).w219048 x.w219048 = w530770 (w560912.v777704 T) x - val T * x.v463997 := fun T => by
    rw [w560912.w401340 hm, w560912.w489059]
  have w526586 : w530770 (w560912.v777704 (w362792 A g⁻¹ S)).w219048 x.w219048 = w530770 (w560912.v777704 S) (g • x) - val S * x.v463997 := by
    rw [← A.tow058570.w808764 g, w656091, w656091, w457557, w962639, w560912.w401340 hm, w560912.w489059,
      A.tow058570.w882102]
    rfl
  have w557086 := w560912.w493756 (le_sup_right : K ≤ S ⊔ K) hc
  have w576080 := w560912.w780691 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := w000746 (w560912.v777704 S) x' x
  have w570428 := w000746 (w560912.v777704 (S ⊓ K)) x x'
  have w074350 := w000746 (w560912.v777704 S) x (g • x)
  have w747348 := w357961.w080701.w936444.w345654 hm S
  have w583709 := w357961.w080701.w936444.w345654 hm (S ⊓ K)
  have d1 : w225675 (w560912.v777704 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg w747348
  have d2 : w225675 (w560912.v777704 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg w583709
  have d3 : w225675 (w560912.v777704 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg w747348
  have w245098 : val (S ⊔ K) * x.v463997 + val (S ⊓ K) * x.v463997 = val S * x.v463997 + val K * x.v463997 := by
    rw [← add_mul, ← add_mul, w919496.w391512]
  have hrel := w919496.w759258 S K
  have hB : w530770 (w560912.v777704 (S ⊔ K)).w219048 x.w219048 + w530770 (w560912.v777704 (S ⊓ K)).w219048 x.w219048 - w530770 (w560912.v777704 K).w219048 x.w219048 -
      w530770 (w560912.v777704 (w362792 A g⁻¹ S)).w219048 x.w219048 ≤ c * w919496.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, w526586, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB w513829
  linarith

end w439130.E.w816080
