module
public import P.M20457
public import P.M14047

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module w351061 w439130.V.w618655 w387988.w233111

theorem w866929 (hloc : w126154) {F : Type} [Field F] [NumberField F]
    {a b c x y : F} {E : ℝ} (hc : c ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (w459568 : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) (hx1 : x + 1 ≠ 0) (hy1 : y + 1 ≠ 0)
    (hint : ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      w x ≤ 1)
    (w740289 : w092658 (w407154 a b c) (w772291 a x y) (w431041 a x y) E) :
    w557612 a b x - 1 ≤ E / finrank ℚ F := by
  classical
  have w911673 : (6 : F) ≠ 0 := by norm_num
  set S : Finset F := (Finset.univ.image (w407154 a b c)).filter (· ≠ 0) with w677583
  have hS : ∀ s ∈ S, s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  have w903681 : ∀ j, w407154 a b c j ≠ 0 → w407154 a b c j ∈ S := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  have hunit : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) → ∀ j, w (w407154 a b c j) ≤ 1 := by
    intro w hw j
    by_cases hj : w407154 a b c j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · exact (hw _ (w903681 j hj)).le
  have w926297 : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    intro w hw
    have w727708 : w 6 = 1 := by simpa [w407154] using hw _ (w903681 3 (by simp [w407154]))
    have w382967 : w c = 1 := by simpa [w407154] using hw _ (w903681 2 (by simpa [w407154] using hc))
    have w534402 : w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
      simpa [w407154] using hw _ (w903681 4 (by simpa [w407154] using hΔ))
    have w986238 : w a ≤ 1 := by simpa [w407154] using hunit w hw 0
    have w779527 : w b ≤ 1 := by simpa [w407154] using hunit w hw 1
    exact ⟨w727708, w986238, w779527, hint w w727708 w382967 w986238 w779527 w534402, w534402⟩
  obtain ⟨p, q, hq, hle⟩ := w974995 hloc S hS w459568 hx hy hdy w926297
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have w713276 : ∀ i, w662774 a x y i ≠ 0 := by
    intro i; fin_cases i <;> simp [w662774, hx, hy, hdy, hx1, hy1, h2, w911673]
  have w513829 := w740289 (fun v _ => w929078 (p v)) (fun w _ => w929078 (q w))
    (fun v => by rw [w388516]; exact w713276 _)
    (fun w => by rw [w388516]; exact w713276 _)
  have hfin : ∀ w : FinitePlace F, ¬ ((∀ j, w407154 a b c j ≠ 0 → w (w407154 a b c j) = 1) ∧
      ∃ _ : Unit, w (w772291 a x y (w929078 (q w))) ≠ 1) := by
    rintro w ⟨w264725, -, hs⟩
    apply hs
    rw [w005943]
    refine hq w fun t ht => ?_
    obtain ⟨w038255, w846707⟩ := Finset.mem_filter.1 ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 w038255
    exact w264725 j w846707
  simp only [hfin, w388516, ite_false, sub_zero] at w513829
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc w557612 a b x - 1 ≤ _ := hle
    _ ≤ E / finrank ℚ F := by rw [w897473.w556843]; gcongr

end w387988.Integral
