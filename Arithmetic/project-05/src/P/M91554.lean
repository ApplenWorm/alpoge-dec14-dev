module
public import P.M16272

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w539281
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

theorem w683670 (hL : w110534) (w552858 : w572412) (w886819 : w725322) (w241891 : w945519)
    (w990074 : w893318) (w819823 : w179014) (w133031 : w558349) (w577424 : v875870.w128115)
    (w472908 : w064737) (w319278 : w463130) (w013289 : w604267.w128115) {G₀ : ℕ → ℕ}
    (w381350 : w096485 G₀) {G : ℕ → ℕ} (h : w532780 G) : w856990 := by
  intro k _ _ V K A p Y W c hK hA hYW r ε hε
  obtain ⟨g, hg⟩ := v983619 (e := w300917 G) (err := fun g d L ↦ L + G (g + d)) hL w552858 w886819 w241891 w990074 w819823
    w133031 w577424 w472908 w319278 w013289 w381350 h k V K A p Y W c hK hA hYW ε hε
  obtain ⟨Z, w512847, w051239⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (w300917 G g))
  refine ⟨Z, w512847, fun w988597 w053395 w369714 w271016 w194647 w403622 w108215 w993194 ↦ ?_⟩
  obtain ⟨C, hC⟩ := w051239 w988597 w053395 w369714 w271016 w194647 w403622 w108215 w993194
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

theorem w669776 (hL : w110534) (w552858 : w572412) (w886819 : w725322)
    (w241891 : w945519) (w990074 : w893318) (w819823 : w179014) (w133031 : w558349)
    (w577424 : v875870.w128115) (w472908 : w064737) (w319278 : w463130)
    (w013289 : w604267.w128115) {G₀ : ℕ → ℕ} (w381350 : w096485 G₀) {G : ℕ → ℕ}
    (h : w765875 G) : w893283 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := v983619 hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w319278 w013289 w381350 h k V K A p
    Y W c hK hA hYW ε hε
  obtain ⟨Z, w512847, w051239⟩ := hg {G g}
  refine ⟨Z, w512847, fun w988597 w053395 w369714 w271016 w194647 w403622 w108215 w993194 r ↦ ?_⟩
  obtain ⟨C, hC⟩ := w051239 w988597 w053395 w369714 w271016 w194647 w403622 w108215 w993194
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j ↦ ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have w418463 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have w121071 : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d ↦ G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le w418463))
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

end w439130.v875870.w604267.w539281

namespace w439130.v875870.w604267

theorem w035212 : w539281 :=
  fun hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w319278 w013289 _ w381350 _ ↦
    ⟨w539281.w683670 hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w319278 w013289 w381350,
      w539281.w669776 hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w319278 w013289
        w381350⟩

end w439130.v875870.w604267
