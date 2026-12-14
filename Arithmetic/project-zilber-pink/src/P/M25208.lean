module
public import P.M63914

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580

variable {g : w566519} {Lp : ℕ}

theorem v298554.w025007 (t : v298554 g Lp) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ t.n) :
    ∃ l : ℕ, (∀ i, l ≤ i → i < l + Lp → (t.trunc r).f i = (t.trunc (r - 1)).f i + 1) ∧
      ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc r).f i = (t.trunc (r - 1)).f i := by
  classical
  have hex : ∃ i, t.w785716 i < r := ⟨g.K, by rw [t.zero g.K le_rfl]; omega⟩
  have hlt : ∀ i, i < Nat.find hex → r ≤ t.w785716 i := fun i hi => not_lt.mp (Nat.find_min hex hi)
  have w112245 : ∀ i, Nat.find hex ≤ i → t.w785716 i < r := fun i hi =>
    lt_of_le_of_lt (t.anti hi) (Nat.find_spec hex)
  have hn : t.n = t.w785716 0 := rfl
  have hLp : Lp ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    have h1 := w112245 (Nat.find hex) le_rfl
    have h2 := t.flat (Nat.find hex) h
    omega
  refine ⟨Nat.find hex - Lp, fun i h1 h2 => ?_, fun i h => ?_⟩
  · have a1 := hlt i (by omega)
    have a2 := w112245 (i + Lp) (by omega)
    simp only [v298554.trunc, Nat.min_def]
    split_ifs <;> omega
  · rcases h with h | h
    · have a1 := hlt i (by omega)
      have a2 := hlt (i + Lp) (by omega)
      simp only [v298554.trunc, Nat.min_def]
      split_ifs <;> omega
    · have a1 := w112245 i (by omega)
      have a2 : t.w785716 (i + Lp) ≤ t.w785716 i := t.anti (by omega)
      simp only [v298554.trunc, Nat.min_def]
      split_ifs <;> omega

theorem v298554.w440580 (t : v298554 g Lp) (r i : ℕ) : (t.trunc r).f i ≤ r := by
  simp only [v298554.trunc]
  omega

theorem v298554.w108328 (t : v298554 g Lp) (i : ℕ) : (t.trunc 0).f i = 0 := by
  simp only [v298554.trunc]
  omega

end w883580
