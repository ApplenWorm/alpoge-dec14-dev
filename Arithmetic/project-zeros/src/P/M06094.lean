module

public import P.M97387
public import P.M27767
public import P.M88122

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w379801.w418987 {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} (S : w379801 h c p) {F z p₂ y₂ : h.W.M.F}
    (t ρ : ℝ≥0) (hρ : 0 < ρ) (hF : F.v463997 = 0) (hz : z.v463997 = 0) (hp₂ : p₂.v463997 = 0) (hy₂ : y₂.v463997 = 0) :
    S.b p₂ (S.v885041 (t • F)) - S.b y₂ (S.v885041 (t • F)) ≤
      t * (w530770 z F + w225675 z ^ 2 / (2 * ρ)) + t * w225675 F * (dist p₂ (z ⊞₂ ρ • F) + dist y₂ (ρ • F)) := by
  have hn : S.w907786 (S.v885041 (t • F)) = 0 := (S.v485645.w453492 (t • F) (t • F)).2.1
  have htF : (t • F).v463997 = 0 := by rw [w357961.w560912.w064075, hF, mul_zero]
  have w464901 : (ρ • F).v463997 = 0 := by rw [w357961.w560912.w064075, hF, mul_zero]
  have w191572 : (z ⊞₂ ρ • F).v463997 = 0 := by rw [w357961.w560912.w115079, hz, w464901, add_zero]
  have hdn : dist (S.v885041 (t • F)) v887503.o = t * w225675 F := by
    have h0 := S.v485645.w128974 (t • F)
    rw [w883580.w738729 htF, w889675] at h0
    exact h0
  have e1 : |S.b p₂ (S.v885041 (t • F)) - S.b (z ⊞₂ ρ • F) (S.v885041 (t • F))| ≤
      dist p₂ (z ⊞₂ ρ • F) * (t * w225675 F) := by
    rw [← hdn]; exact w883580.w157526 S.v485645 hp₂ w191572 hn
  have e2 : |S.b y₂ (S.v885041 (t • F)) - S.b (ρ • F) (S.v885041 (t • F))| ≤ dist y₂ (ρ • F) * (t * w225675 F) := by
    rw [← hdn]; exact w883580.w157526 S.v485645 hy₂ w464901 hn
  have w694113 : S.b (z ⊞₂ ρ • F) (S.v885041 (t • F)) ≤ w225675 (z ⊞₂ ρ • F) * (t * w225675 F) := by
    have h0 := S.v485645.w459121 (z ⊞₂ ρ • F) (S.v885041 (t • F))
    rw [w883580.w738729 w191572] at h0
    rw [← hdn]
    exact (le_abs_self _).trans h0
  have w033666 : (ρ : ℝ) * (t * w225675 F ^ 2) ≤ S.b (ρ • F) (S.v885041 (t • F)) := by
    have h0 := (S.v485645.w429547 (ρ • F) (t • F)).1
    rw [w883580.w738729 w464901, w883580.w738729 htF, w126598, w659468, w206583] at h0
    exact h0
  have w574061 : w225675 (z ⊞₂ ρ • F) ^ 2 = w225675 z ^ 2 + (ρ : ℝ) ^ 2 * w225675 F ^ 2 + 2 * ρ * w530770 z F := by
    rw [w909958, w889675, w659468]
    ring
  have w694965 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have w727708 : w225675 F * w225675 (z ⊞₂ ρ • F) ≤ ρ * w225675 F ^ 2 + w530770 z F + w225675 z ^ 2 / (2 * ρ) := by
    have hsq := sq_nonneg ((ρ : ℝ) * w225675 F - w225675 (z ⊞₂ ρ • F))
    have hr : (ρ : ℝ) * (ρ * w225675 F ^ 2 + w530770 z F + w225675 z ^ 2 / (2 * ρ)) =
        ρ ^ 2 * w225675 F ^ 2 + ρ * w530770 z F + w225675 z ^ 2 / 2 := by
      field_simp
    have key : (ρ : ℝ) * (w225675 F * w225675 (z ⊞₂ ρ • F)) ≤
        (ρ : ℝ) * (ρ * w225675 F ^ 2 + w530770 z F + w225675 z ^ 2 / (2 * ρ)) := by
      rw [hr]
      nlinarith [hsq, w574061]
    exact le_of_mul_le_mul_left key w694965
  have w586233 := mul_le_mul_of_nonneg_left w727708 t.2
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, w694113, w033666, w586233]

end w920300
