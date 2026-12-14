import P.M39488
import P.M07097
import P.M88122

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892.w727035.w442859
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v902892

theorem w121564 {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ}
    {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') (t : ℤ × ℤ)
    (ht : F.E.w932892 (v385319 t)) :
    w225675 (F.v892529 t).w219048 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.w492462), w322504.w553964 (F.E.w915440 (e + 1)) -
        (2 * F.E.w492462 + 1) * ∑ v, (F.E.z v).v463997 - F.E.w492462 * (F.E.w492462 + 1) * A.M.v296260 -
        (∑ v, (F.E.z v).v463997) ^ 2 := by
  have a := w904492.v999155.w584842 F.E.tov999155 ht.1
  have b := w904492.v999155.w818702 F.E.tov999155 ht.1
  rw [w904492.v999155.w775319 F.E.tov999155 ht] at a b
  have hm : v296260 (A.M.Sub Unit) = 1 := A.mass
  rw [w560912.w643623 hm, w194980.v892529]
  rw [b]
  linarith

theorem w540303 (w479898 : w780269) : w651097 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ w225675 (F.v892529 s).w219048 := dist_nonneg
  have w570428 : 0 ≤ w225675 (F.v892529 s').w219048 := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq w570428, w121564 F s (w479898 F s hs),
      w121564 F s' (w479898 F s' hs')]

theorem w315098 : w769888 := fun _ _ _ w479898 => w540303 w479898

end w439130.E.v902892.w727035.w442859
