module
public import P.M75280

@[expose] public section

namespace w439130.v447140.v804606

private theorem w572607 {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hf : w905459 f L B) {k : ℕ} (hk : f k = 0) : ∃ k' ≤ B + L, f k' = 0 := by
  by_cases hkle : k ≤ B + L
  · exact ⟨k, hkle, hk⟩
  · have w245098 := Nat.mod_lt (k - (B + 1)) hL
    refine ⟨B + 1 + (k - (B + 1)) % L, by omega, ?_⟩
    refine (hf _ _ (by omega) (by omega) ?_).2 hk
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : B + 1 ≤ k)]

theorem w813665 : w176810 := by
  intro P B hper N M c u0 hc hu ⟨k, hk⟩
  obtain ⟨hP, w512847⟩ := hper N M c u0 hc hu
  exact w572607 hP w512847 hk

end w439130.v447140.v804606
