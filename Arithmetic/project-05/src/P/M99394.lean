module
public import P.M16620
public import P.M40891

@[expose] public section

namespace w387988

open w351061 Polynomial

theorem w061156 {K : ℕ → ℕ → ℕ → ℕ} (hK : w324264 K) (W n : ℕ)
    {s : Finset ℕ} (hs : s ⊆ Finset.range W) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) :
    max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K s.card (W ^ s.card) n : ℝ) * (w856042 (∏ t ∈ s, (a + t * b)) : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
    push_cast; rfl
  have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
    Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have w713276 : w808530 (∏ t ∈ s, (X + C (t : ℤ))) a b ≠ 0 := by
    rw [w683307, hcast]
    exact_mod_cast hpos.ne'
  have h := hK _ (w524575 s) (W ^ s.card) n (w850757 hs) a b hcop w713276
  rw [w543847, w683307, hcast, Int.natAbs_natCast] at h
  simpa using h

end w387988
