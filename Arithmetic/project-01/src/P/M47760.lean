module
public import P.M36394

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307
open w439130.v896959 (w168457 w627752)

private lemma w940089 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem w371748 : w511563 := by
  intro hL hP d
  refine ⟨2 * d ^ 2 + 2 * d, fun F _ _ hd D T hD w432260 => ?_⟩
  obtain ⟨w970660, hx⟩ := hL F
  have w110546 : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by rw [w940089, hd]
  have hD0 : 0 ≤ w168457 D := (hx D D).2.2.2.1
  have hT : 0 ≤ T := hD0.trans w432260
  have w446003 : v023688 (Algebra.norm ℤ D) ≤ d * w168457 D := by
    have := (hx D D).2.2.2.2.2.2.1
    rwa [hd] at this
  have w599326 := (hx D D).2.2.2.2.2.2.2.1 hD
  have w958299 : (d : ℝ) * w168457 D ≤ d * T := mul_le_mul_of_nonneg_left w432260 (by linarith)
  obtain ⟨ζ, -, hζ, w175387⟩ := hP F ⊤ (by simp) (fun w => T - Real.log (w (D : F))) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w098827, ← w599326]
    linarith)
  rw [hd] at w175387
  set E : ℝ := 2 * d * w627752 F with hE
  have w110550 : (ζ : F) ≠ 0 := by exact_mod_cast hζ
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD
  have hw : ∀ w : InfinitePlace F, T - E ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ T + E := by
    intro w
    have h := abs_le.mp (w175387 w)
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * D by push_cast; rfl, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr w110550).ne'
      (InfinitePlace.pos_iff.mpr hDF).ne']
    constructor <;> linarith [h.1, h.2]
  have w742597 : ζ * D ≠ 0 := mul_ne_zero hζ hD
  have w210477 : w168457 (ζ * D) ≤ T + E := by
    refine ((hx (ζ * D) 0).2.2.2.2.2.2.2.2.1 (T + E) (by positivity)).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast w742597)
    exact (Real.log_le_iff_le_exp hpos).mp (hw w).2
  have w427545 : d * (T - E) ≤ v023688 (Algebra.norm ℤ (ζ * D)) := by
    rw [(hx (ζ * D) 0).2.2.2.2.2.2.2.1 w742597, ← w098827, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w).1 (Nat.cast_nonneg _)
  have w763776 : w168457 ζ ≤ w168457 (ζ * D) + ((d : ℝ) - 1) * w168457 D := by
    have := (hx ζ D).2.2.2.2.1 hD
    rwa [hd] at this
  have w811978 : ((d : ℝ) - 1) * w168457 D ≤ ((d : ℝ) - 1) * T := mul_le_mul_of_nonneg_left w432260 (by linarith)
  have hsq : 0 ≤ (d : ℝ) ^ 2 * w627752 F := by positivity
  have hdl : 0 ≤ (d : ℝ) * w627752 F := by positivity
  refine ⟨ζ, hζ, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

end w439130.v262029.w487073.w836271
