import P.M16869
import P.M01568
import P.M97386
import P.M50505
import P.M91635

noncomputable section
namespace w439130.V.v801307
open NumberField Module w439130.v896959 w439130.F w351061

theorem w726462 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ w168457 x := by
  have h := w558565 F x 1 one_ne_zero
  have w477261 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : w370835 (1 : 𝓞 F) = 0 := by simp [w370835]
  rw [w477261, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w168457 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold w168457
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (w577574 w _))
  rw [← Finset.sum_mul, w889461] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * w168457 x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem w347384 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    v023688 (Algebra.norm ℤ x) = w370835 x := by
  unfold v023688 w370835
  rw [max_eq_right (w315140.w630491 x hx)]

theorem w692435 : w291650 := by
  intro F _ _
  refine ⟨w116434, fun x y => ?_⟩
  obtain ⟨hmul, w081924, hneg, hnn, w157548, hnorm, -, hint⟩ := w220073 F x y
  refine ⟨hmul, w081924, hneg, hnn, w157548, w726462 x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * w168457 (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [v023688] using this
    · rw [w347384 x hx]
      exact (hnorm hx).2
  · intro hx
    rw [w347384 x hx, w961397 x hx]
  · intro L hL
    refine ⟨fun h w => ?_, w601612 hL⟩
    have h1 : w (x : F) ≤ Real.exp (w168457 x) := by
      unfold w168457
      rw [Real.exp_log (by positivity)]
      exact (w577574 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem w869169 : w802908 := w694273

end w439130.V.v801307
