module
public import P.M18644
public import P.M92575
public import P.M98863

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w047857.w497843

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w731314 (D : ℕ) (s : (w702044 p)ˣ) : (X.v945348 0).tor p D s = 1 := by
  apply Units.ext
  rw [w816164.w808315, Units.val_one]
  unfold w248723.v945348
  rw [w668163 (X.w486091 0) ((w307823.w117665 p D).map fun i => (s : w702044 p) ^ i)]
  have hf : ((fun a => (s : w702044 p) ^ w037675 p D a) ∘ v957874 0) = 1 := by
    funext x
    have hl : w357961.w560388.v957874 0 x = 0 := by
      unfold w357961.w560388.v957874
      exact Finsupp.sum_zero_index
    have w270562 : w357961.w560388.w037675 p D 0 = 0 := by
      unfold w357961.w560388.w037675
      simp
    simp only [Function.comp_apply, hl, w270562, Pi.one_apply, zpow_zero]
  rw [hf, w165171]

theorem w584902 {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : w509634 (X.v945348 k) p y) (t : ι → (w702044 p)ˣ) :
    w249114 p (fun D i => w287216 ((X.v945348 (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => w287216 ((X.v945348 k).tor p D (t i)) • y D i := by
  have w900903 : ∀ k' : ℕ →₀ ℤ, ∀ D i, (X.v945348 k').w697109 (((X.v945348 (-k)).tor p D (t i))⁻¹).1 := fun k' D i => by
    have hc : (X.v945348 k').w697109 ((X.v945348 (-k)).tor p D (t i)).1 := by
      rw [w816164.w808315]
      exact X.w533742 k' (-k) _
    exact hc.v308409
  have w579332 := h.v791575 (u := fun D i => ((X.v945348 (-k)).tor p D (t i))⁻¹) (w900903 k)
  have hzk' := (w248723.w526364 h).v791575 (u := fun D i => ((X.v945348 (-k)).tor p D (t i))⁻¹) (w900903 (-k))
  have S := w248723.w932938 w579332 hzk' t
  refine (w249114.v712382 fun D i => ?_).trans (S.trans (w249114.v712382 fun D i => ?_))
  · rw [add_neg_cancel, w731314 X D (t i), map_one, one_smul]
  · rw [← mul_smul, ← map_mul, mul_inv_cancel_right]

end w920300.w047857.w497843
