module
public import P.M97133
public import P.M38463
public import P.M43925

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961 NumberField

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w527688 (hb : ∀ j, b j = (ω j : L)) (deg : v622112 A) (S : w613781.W.M.Sub κ) (hS : w613781.W.v968609 S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.v918804 (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S) ≤
        (Fintype.card D * w322504.w553964 S) * Real.log (NumberField.house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := w110590 ω
  set H : ℝ := ∑ j, house ((ω j : 𝓞 L) : L)
  have w152520 : 0 ≤ H := Finset.sum_nonneg fun j _ => house_nonneg _
  set M : ℝ := c₀ * (H + 1) with hM
  have hlg : 0 ≤ (Fintype.card D : ℝ) * w322504.w553964 S := mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 S)
  refine ⟨(Fintype.card D * w322504.w553964 S) * Real.log M +
      Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)), fun a ha => ?_⟩
  set g := v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hinj : Function.Injective g.mulVec := by
    refine w245114 ω ?_
    intro v w hvw
    have h1 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec v = a • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec w = a • w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, h2] at hvw
    exact smul_right_injective _ ha hvw
  have w102701 := deg.w373349 g (w613781.e κ S) (w613781.w918207 S hS) hinj
  rw [w613781.w166945 ω hb a ha S] at w102701
  have w240723 : A.v918804 g (w613781.e κ S) ≤ w322504.w553964 (w613781.e κ S) * Real.log (v232916 g) + w522081 g := by
    linarith only [w102701]
  rw [w613781.w878645] at w240723
  have w575453 : w522081 g ≤ Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) := by
    unfold w522081
    calc _ ≤ ∑ _k : κ × D, Real.log (1 + Fintype.card (κ × D)) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ Fintype.card (κ × D) := by
            exact_mod_cast Finset.card_filter_le _ _
          linarith
      _ = _ := by simp
  have w800715 : 1 ≤ c₀ * house (a : L) := by
    have hr : ω.repr a ≠ 0 := by simpa using ha
    obtain ⟨j, hj⟩ : ∃ j, ω.repr a j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (Finsupp.ext h)
    calc (1 : ℝ) ≤ |(ω.repr a j : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hj
      _ ≤ c₀ * house (a : L) := hrep a j
  have ha0 : 0 ≤ house (a : L) := house_nonneg _
  have w515705 : 1 ≤ M * house (a : L) := by
    have : c₀ * house (a : L) ≤ M * house (a : L) := by
      rw [hM]
      apply mul_le_mul_of_nonneg_right _ ha0
      nlinarith
    linarith
  have w023342 : ∀ p q, |((g p q : ℤ) : ℝ)| ≤ M * house (a : L) := by
    intro p q
    have hx : house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 : 𝓞 L)) : L) ≤ house (a : L) := by
      by_cases h : p.1 = q.1
      · simp [h]
      · have h0 : house (0 : L) = 0 := by
          have := (house_intCast (0 : ℤ) : house ((0 : ℤ) : L) = _)
          simpa using this
        simpa [Matrix.one_apply_ne h, h0] using ha0
    have w972332 : house ((ω q.2 : 𝓞 L) : L) ≤ H :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 L) : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ q.2)
    calc |((g p q : ℤ) : ℝ)|
        ≤ c₀ * house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 * ω q.2 : 𝓞 L)) : L) := hrep _ _
      _ ≤ c₀ * (house (a : L) * H) := by
          apply mul_le_mul_of_nonneg_left _ hc₀
          push_cast
          exact (house_mul_le _ _).trans (mul_le_mul hx w972332 (house_nonneg _) ha0)
      _ ≤ M * house (a : L) := by
          rw [hM]
          nlinarith [mul_nonneg hc₀ ha0]
  have hsup : (v232916 g : ℝ) ≤ M * house (a : L) := by
    have : v232916 g ≤ ⌊M * house (a : L)⌋₊ := by
      unfold v232916
      refine Finset.sup_le fun p _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact w023342 p.1 p.2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
  have w463900 : Real.log (v232916 g) ≤ Real.log M + Real.log (house (a : L)) := by
    have w646646 : M ≠ 0 := by
      rintro h
      rw [h, zero_mul] at w515705
      linarith
    have w485610 : house (a : L) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at w515705
      linarith
    rw [← Real.log_mul w646646 w485610]
    rcases (Nat.cast_nonneg (v232916 g) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg w515705
    · exact Real.log_le_log hpos hsup
  calc A.v918804 g (w613781.e κ S)
      ≤ (Fintype.card D * w322504.w553964 S) * Real.log (v232916 g) + w522081 g := w240723
    _ ≤ (Fintype.card D * w322504.w553964 S) * (Real.log M + Real.log (house (a : L))) +
          Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) :=
        add_le_add (mul_le_mul_of_nonneg_left w463900 hlg) w575453
    _ = _ := by ring

end w493996

end w883580.Field
