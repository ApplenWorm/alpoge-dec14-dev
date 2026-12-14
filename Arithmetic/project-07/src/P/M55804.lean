module
public import P.M50596

@[expose] public section

namespace w439130.v648205.w519749
open MvPolynomial w439130.v648205.w626428

private lemma w548426 (f : w260135) (hf : f ≠ 0) : v256876 f 1 f.totalDegree := by
  have hw : ∀ m : Fin 2 →₀ ℕ, wt 1 m = ((m.sum fun _ e => e : ℕ) : ℚ) := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hw]
    exact_mod_cast le_totalDegree hm
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      fun s => s.sum fun _ e => e
    exact ⟨m, hm, by rw [hw, totalDegree, he]⟩

theorem w855713 : w054365 := by
  intro w479898 hRoot w319278 hOdd w819823 hEven f a w795580 ha hirr
  have hf : f ≠ 0 := by
    rintro rfl
    simp at w795580
  have htop := w548426 f hf
  rcases Nat.eq_zero_or_pos (v490912 f 1 f.totalDegree a) with h0 | hpos
  · exact Or.inl (w479898 f a w795580 ha h0)
  have hnr : ¬ ((1 : ℚ).num = 1 ∧ ∃ r : ℚ, a ^ (1 : ℚ).den = r) := by
    rintro ⟨-, r, hr⟩
    exact hirr ⟨r, by simpa using hr.symm⟩
  rcases hRoot f 1 f.totalDegree a htop one_pos le_rfl ha hpos hnr with
    h | ⟨h, -⟩ | ⟨-, hμ, w159613⟩ | ⟨-, hμ, hk, w159613⟩ | ⟨hμ, -⟩
  · exact Or.inl (w319278 f 1 f.totalDegree a htop one_pos le_rfl ha hpos h)
  · norm_num at h
  · set k := v490912 f 1 f.totalDegree a with w082246
    rw [hμ] at htop w082246
    exact Or.inl (hOdd f k a htop ha hirr w159613 hpos w082246.symm)
  · set k := v490912 f 1 f.totalDegree a with w082246
    rw [hμ] at htop w082246
    rcases w819823 f k a htop w159613 hk w082246.symm with w223238 | ⟨b, hb⟩
    · exact Or.inr w223238
    · exact Or.inl (hEven f k a b hirr w159613 hk hb)
  · have : (f.totalDegree : ℚ) = 2 := hμ
    have : f.totalDegree = 2 := by exact_mod_cast this
    omega

end w439130.v648205.w519749
