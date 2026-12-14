module
public import P.M38826

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466

theorem w818076 (w : w178017) {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J J' : w.w514595 sc q a)
    {X X' : w131897 → ZMod q} (hX : w369767 X) (hX' : w369767 X') {Γ : Type} [Fintype Γ]
    (f : ZMod q → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    w530770 (J.Y X) (w851296 w.A.tow058570 (f ∘ X)) ≤ w530770 (J'.Y X') (w851296 w.A.tow058570 (f ∘ X')) + 40 * sc.e * √sc.T := by
  have w399197 : w530770 (J.Y X) (w851296 w.A.tow058570 (f ∘ X)) = w530770 (J.Y X') (w851296 w.A.tow058570 (f ∘ X')) :=
    Eqv.w360990 (x := J.Y) (y := fun E : w131897 → ZMod q => w851296 w.A.tow058570 (f ∘ E)) J.eqv
      (fun g E hE => w700113 g (hE.1.comp f)) hX' hX
  have hpr : v780494 (fun ω => w136914 X' ω ≠ w136914 X' ω) ≤ sc.τ / 2 := by
    have h0 : v780494 (fun ω => w136914 X' ω ≠ w136914 X' ω) = 0 := by simp [v780494]
    rw [h0]; linarith [sc.w282656]
  have hdist : dist (J.Y X') (J'.Y X') ≤ 20 * sc.e := w178017.w514595.w642359 w J J' hX' hX' hpr
  have hH : H (f ∘ X') ≤ sc.T := by
    have h1 : H (f ∘ X') ≤ H X' := w899499 hX'.1 (fun ω ω' h => by simp [Function.comp, h])
    rw [hX'.H, ZMod.card] at h1
    exact h1.trans J.w221366
  have w404670 : 0 ≤ sc.T := by linarith [sc.w487912]
  have w254702 : w225675 (w851296 w.A.tow058570 (f ∘ X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (w603083 _), w761826 (hX'.1.comp f)]
    exact Real.sqrt_le_sqrt hH
  have hsub : |w530770 (w851296 w.A.tow058570 (f ∘ X')) (J.Y X') - w530770 (w851296 w.A.tow058570 (f ∘ X')) (J'.Y X')| ≤
      w225675 (w851296 w.A.tow058570 (f ∘ X')) * dist (J.Y X') (J'.Y X') := w366186 _ _ _
  rw [w044525 (w851296 _ _) (J.Y X'), w044525 (w851296 _ _) (J'.Y X')] at hsub
  have he : 0 ≤ sc.e := sc.w126749.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have w728137 : w225675 (w851296 w.A.tow058570 (f ∘ X')) * dist (J.Y X') (J'.Y X') ≤ √sc.T * (20 * sc.e) :=
    mul_le_mul w254702 hdist dist_nonneg hs
  have := (le_abs_self _).trans hsub
  rw [w399197]
  nlinarith [mul_nonneg he hs]

end w883580
