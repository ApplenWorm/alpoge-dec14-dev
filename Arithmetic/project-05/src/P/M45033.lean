module
public import P.M01028

public section

namespace w439130.w409989.w451509

theorem w057250 : w847596 := by
  intro w907166 m hm
  obtain ⟨i, hi, w588651, hsq⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ Squarefree (m + i) := by
    by_contra h
    push Not at h
    exact lt_irrefl m (w907166 m m hm h)
  have hmem : i ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)} := ⟨hi, hsq⟩
  unfold w653881
  exact ⟨(Nat.sInf_mem ⟨i, hmem⟩).1, (Nat.sInf_le hmem).trans w588651⟩

end w439130.w409989.w451509
