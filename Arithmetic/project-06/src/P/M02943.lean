import P.M01500

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open NumberField

private lemma w174658 {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma w215157 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma w307030 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) (hc : 1 ≤ w281795 F * c)
    (hx : w961176 x c) :
    (w281795 F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * w281795 F * c) ^ Module.finrank ℚ F := by
  rw [w215157, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem w157788 : w646504 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * w281795 F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * w281795 F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have w115161 : house (x : F) ≤ 3 * w281795 F * c := w174658 _ hB hconj
  obtain ⟨hlo, hhi⟩ := w307030 x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have w159769 : w439130.v023688 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [w439130.v023688, max_eq_right hN1]
  refine ⟨fun φ => ?_, w115161, ?_, ?_⟩
  · refine w115161.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [w439130.w906888.w370835, w159769, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [w439130.w906888.w370835, w159769, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end w439130.w906888.w735106.v105787
