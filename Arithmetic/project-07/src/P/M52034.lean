module
public import P.M35415

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w251721

theorem w370416 : w933706 := by
  intro hV G G' hL F K _ _ _ _ P t y D g H hM hD hP w550723
  obtain ⟨hG, hGG'⟩ := hL
  have mono : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    ((w174552 G hG).2.2.2.1 i 99 g g hi le_rfl).trans (hGG' g)
  have w045681 : ∀ i, i ≤ 99 → (G^[i] g : ℝ) ≤ G' g := fun i hi => by exact_mod_cast mono i hi
  have hH : 0 ≤ H := (w189626 P 0 0).1.trans w550723
  refine ⟨(w391298 hV hG hM hP hD).trans (by exact_mod_cast mono 6 (by norm_num)), ?_⟩
  intro a b ha hb
  refine ⟨fun f hf => ?_, fun ha0 => ?_, fun w838079 => ?_⟩
  · rcases hf with rfl | rfl | rfl | rfl
    · exact w645148 (w296842 hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact w645148 (w554532 hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact w645148 (w250863 hG hM hP w550723 ha) (mono 4 (by norm_num))
        (by gcongr; simpa using mono 4 (by norm_num))
    · exact w645148 (w460477 hG hM hP w550723 hD ha) (mono 12 (by norm_num))
        (by gcongr; simpa using mono 12 (by norm_num))
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((w745810 hV hG hM hP w550723 ha ha0).trans (by exact_mod_cast mono 6 (by norm_num)))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      have : 0 ≤ 1 + H + ht (v080867 O t) + ht (v080867 O y) := by
        have := w324144 (v080867 O t); have := w324144 (v080867 O y); linarith
      exact mul_le_mul_of_nonneg_right (w045681 6 (by norm_num)) this
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((w348586 hV hG hM hP w550723 ha hb w838079).trans (by exact_mod_cast mono 20 (by norm_num)))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    have : 0 ≤ 1 + H + ht (v080867 O a) := by have := w324144 (v080867 O a); linarith
    exact mul_le_mul_of_nonneg_right (w045681 20 (by norm_num)) this

end w387988.w897473
