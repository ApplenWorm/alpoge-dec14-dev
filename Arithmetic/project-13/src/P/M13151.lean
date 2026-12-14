import P.M39488

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892.w727035.w194980
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v902892

theorem w440988 : w780269 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [v385319] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = w837720 ℚ (w353126.v272779 (N v)) := by rw [F.E.cast v, F.w858857 v]
  have hl := w353126.w994430 F.E.tov999155 hg s.1 s.2
  change F.E.tov999155.v957874 v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem w858799 : w648304 := fun _ _ _ => w440988

theorem w222168 {σ : Type} [DecidableEq σ] (Z : σ → v936915) (α γ : σ) : w519805 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [w519805]
  · simp [w519805, Function.update_of_ne h]

theorem w681534 (hV : w994447) : w379816 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w546358,
      w018676, w169809⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : w354531, w932892 (w060389 g Z) (w519805 Z α γ 1 (N v))
      (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := w018676 Z z π hC α γ hαγ (N v)
    have w606045 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have w354342 := Real.exp_pos (z γ - z α)
    have h2 := w546358 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right w606045 w354342.le])
    obtain ⟨g, hg⟩ := w169809 Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose w586492 hg0 using key
  let g : Fin k → w354531 := fun v => if N v = 0 then 1 else w586492 v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : v746865.w494126 A k :=
    { g := fun v => w837720 ℚ (w353126.v272779 (N v))
      det := fun v => by simp [w837720, Matrix.det_fin_two]
      w560302 := fun v w hvw e => hvw (hinj (by
        simp [w837720] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => w352097.w028290 (A := A.tow058570) hint (g v)
      w858857 := fun v => w353126.v272779 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.v481252 (g v)
      H := H
      bound := fun v => by
        unfold v232916
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [w353126.v272779, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
      hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [v780494]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, w222168]
    change v780494 (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [v780494] using h0
  · have e : g v = w586492 v := if_neg h
    rw [e]
    exact hg0 v

theorem w033874 : w167034 := fun hV _ _ => w681534 hV

end w439130.E.v902892.w727035.w194980
