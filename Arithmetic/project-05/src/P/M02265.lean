module
public import P.M60889

@[expose] public section

namespace w439130.w409989

namespace w863441

theorem w132579 (m : ℕ) : {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}.Nonempty := by
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (m + 1)
  refine ⟨p - m, by omega, ?_⟩
  rw [Nat.add_sub_cancel' (by omega)]
  exact hp.squarefree

theorem w022180 (m : ℕ) : 1 ≤ w653881 m ∧ Squarefree (m + w653881 m) :=
  Nat.sInf_mem (w132579 m)

end w863441

open w863441 in
theorem w155651 : w863441 := by
  intro m g hg
  constructor
  · rintro rfl
    refine ⟨(w022180 m).2, fun i hi hig hsq => ?_⟩
    have hle : w653881 m ≤ i := Nat.sInf_le ⟨hi, hsq⟩
    omega
  · rintro ⟨hsq, hnot⟩
    apply le_antisymm
    · exact Nat.sInf_le (⟨hg, hsq⟩ : g ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)})
    · by_contra hlt
      rw [not_le] at hlt
      exact hnot _ (w022180 m).1 hlt (w022180 m).2

end w439130.w409989
