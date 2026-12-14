module
public import P.M97119

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

theorem w903917 (hL : w110534) (w552858 : w572412) (w886819 : w725322) (w241891 : w945519)
    (w990074 : w893318) (w819823 : w179014) (w133031 : w558349) (w577424 : w128115)
    (w472908 : w064737) {G₀ : ℕ → ℕ} (w381350 : w096485 G₀) {G : ℕ → ℕ} (h : w935896 G) : w970764 := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := v983619 hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w381350 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, w512847, w051239⟩ := hg {G g}
  refine ⟨Z, w512847, fun w988597 w053395 w627752 w194647 w403622 w970660 r => ?_⟩
  obtain ⟨C, hC⟩ := w051239 w988597 w053395 w627752 w194647 w403622 w970660
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j => ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have w418463 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have w121071 : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d => G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le w418463))
  have w262360 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have w032394 : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right w121071 (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have w906346 : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * w053395.v319926 P + C := key
    _ ≤ ε * w053395.v319926 P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end w439130.v875870.w066109
