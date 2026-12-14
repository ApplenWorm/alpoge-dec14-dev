import P.M18539

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w273078
variable {A : v166225}

theorem w675803 (π : A.w682678) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527) (S : A.M.Sub κ) :
    A.B.red π (S.v663963 (v341367 t)) ≤ (A.B.red π S).v663963 (t.map π.v163401) := by
  rw [← v747052.Sub.v750146]
  exact (A.B.w026524 π t _).trans ((A.B.red π).monotone (v747052.Sub.v142627 _ _))

theorem w491604 (π : A.w682678) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (w982506.lam z R) ≤ w982506.lam (fun v => A.w420401 π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := w675803 π (fun (_ : Unit) i => if i = j then (1 : A.v129527) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : v341367 (fun (_ : Unit) i => if i = j then (1 : A.v129527) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [v341367, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.v129527) else 0) π.v163401 =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem w864523 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k} (h : E.w540751 π E') (e : ℕ) :
    A.B.red π (E.w915440 e) ≤ E'.w915440 e := by
  rw [w982506.w344192 E.tov999155 E.cast E.one, w982506.w344192 E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := w675803 π (w837720 A.v129527 (w982506.co E.w858857 E.R e)) (w982506.lam E.z E.R)
  have e₁ : v341367 (w837720 A.v129527 (w982506.co E.w858857 E.R e)) = w837720 A.F (w982506.co E.w858857 E.R e) := by
    ext i j
    simp [v341367, w837720]
  have e₂ : (w837720 A.v129527 (w982506.co E.w858857 E.R e)).map π.v163401 = w837720 _ (w982506.co E.w858857 E.R e) := by
    ext i j
    simp [w837720]
  rw [e₁, e₂] at h₁
  exact h₁.trans (v747052.Sub.v698166 _ (w491604 π E.z E.R))

theorem w236813 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k} (h : E.w540751 π E') (s : A.v129527)
    (e : ℕ) :
    w919496.rel ((E'.w915440 e).map (w781849 (π.v163401 s, 1) e) : (A.v163401 π).M.Sub Unit)
      (A.v040221 π ((E.w915440 e).map (w781849 ((s : A.F), 1) e))) ≤ w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) := by
  have low := A.B.w026524 π (w781849 (s, 1) e) (E.w915440 e)
  rw [w904492.w805920, v341367, w904492.w805920, map_one, map_one] at low
  refine (w919496.w895721 _ low).trans ?_
  rw [← w322504.w377411, ← A.B.w884336 π (E.w915440 e), ← w322504.w462199 (w864523 E h e)]
  exact ENNReal.toReal_mono (w322504.w306537 _ _) (w924590.w112482 _ _ _ _)

theorem v187697 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k} (h : E.w540751 π E') {s : A.v129527}
    (hs : E'.w932892 (π.v163401 s, 1)) : E.w932892 ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.w858857 v 0 0 : A.v129527) * s + (E.w858857 v 0 1 : A.v129527) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [w904492.v999155.v957874, E.cast v, w837720] using h₀
  simpa [w904492.v999155.v957874, h.1 v, w837720] using congrArg π.v163401 int

end w273078

open w273078 in
theorem w314736 : w273078 := by
  intro A k E π E' s h hs'
  have hp := v187697 E h hs'
  have w181890 : E'.w492462 = E.w492462 := by rw [w904492.v999155.w492462, h.2.2, w904492.v999155.w492462]
  have hx : w510657 (E'.v892529 (π.v163401 s, 1)) 1 E.w492462 :=
    w438137.2 (w181890 ▸ E'.w775319 hs' ▸ E'.w093978 hs'.1)
  have hy : w510657 (A.w420401 π (E.v892529 ((s : A.F), 1))) 1 E.w492462 :=
    w438137.2 (v166225.w267651 π (E.w775319 hp ▸ E.w093978 hp.1))
  have mean : (E'.v892529 (π.v163401 s, 1)).v463997 = (A.w420401 π (E.v892529 ((s : A.F), 1))).v463997 := by
    rw [v166225.w194888, ← E.w775319 hp, ← E'.w775319 hs', E.w818702 hp.1, E'.w818702 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact v166225.w194888 π (E.z v)
  have l1 : ∫ a, w919496.rel ((E'.v892529 (π.v163401 s, 1)).step a) ((A.w420401 π (E.v892529 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (E'.w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1))) := by
    rw [w095602 one_pos (r := E.w492462) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => w919496.w644840 (by rw [hy.w694196.low a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => w919496.w644840 (by rw [hx.2.2 a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [w982506.w988747 _
      fun a => w919496.rel ((E'.v892529 (π.v163401 s, 1)).step a) ((A.w420401 π (E.v892529 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [v166225.w345391, w982506.w423134 E.tov999155 hp, ← w181890, w982506.w423134 E' hs']
    exact w236813 E h s _
  have law := (w560912.w542077 hx.w694196 hy.w694196).1
  rw [w560912.w349975 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.w492462.cast_nonneg (α := ℝ))]

end w439130.w906888.v602443.w514021
