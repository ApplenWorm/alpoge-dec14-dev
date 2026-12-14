import P.M99403
import P.M75911

set_option autoImplicit false
namespace w341306.w618655

theorem w762800 : w144199 → w024359 := by
  intro sh K _ _ B hB
  obtain ⟨m, h1, h2⟩ := w283218.v952775 hB (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨T, h3, h4⟩ := w283218.w361913 K (Real.exp B) m (Real.one_le_exp (zero_le_one.trans hB)) h1 {x | Height.logHeight₁ x ≤ B}
    fun x hx => by
      obtain ⟨⟨b, w277002, w747348, w583709⟩, c⟩ := (sh K x).1
      have e : Real.exp (Height.logHeight₁ x) ≤ Real.exp B := Real.exp_le_exp.2 hx
      exact ⟨⟨b, w277002, w747348.trans e, w583709⟩, fun ι => (c ι).trans e⟩
  exact ⟨T, (Nat.cast_le.2 h3).trans h2, h4⟩

end w341306.w618655
