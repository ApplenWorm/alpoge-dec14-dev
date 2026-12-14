module
public import P.M97119

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

theorem w943395 (hL : w110534) (w552858 : w572412) (w886819 : w725322) (w241891 : w945519)
    (w990074 : w893318) (w819823 : w179014) (w133031 : w558349) (w577424 : w128115)
    (w472908 : w064737) {G₀ : ℕ → ℕ} (w381350 : w096485 G₀) {G : ℕ → ℕ} (h : w413179 G) : w597841 := by
  intro k _ _ V K A p D hK hA hD r ε hε
  obtain ⟨g, hg⟩ := v983619 (e := w300917 G) (err := fun g d L ↦ L + G (g + d)) hL w552858 w886819 w241891 w990074 w819823
    w133031 w577424 w472908 w381350 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, w512847, w051239⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (w300917 G g))
  refine ⟨Z, w512847, fun w988597 w053395 w627752 w194647 w403622 w970660 ↦ ?_⟩
  obtain ⟨C, hC⟩ := w051239 w988597 w053395 w627752 w194647 w403622 w970660
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have w795580 : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have w142592 : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le w795580)
  have w121071 : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) w142592
  have hbound := hC F P hP (Finset.mem_image_of_mem _ w142592) T j
  have w157548 : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast w121071
  simp only [add_div] at hbound
  unfold w810027
  linarith

end w439130.v875870.w066109
