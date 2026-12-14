module

public import P.M39422

@[expose] public section

namespace w920300.w124839.w058878

theorem w241661 {η β a Δ : ℝ} (hη : 0 < η) (w333829 : η ≤ β) (w291315 : 4 * β ≤ Δ)
    (ha : 0 ≤ a) :
    ∑ s ∈ w341811 η β a Δ, Real.exp ((s : ℝ) * η / 2) ≤ Δ / η * Real.exp ((a + Δ) / 2) := by
  have hβ : 0 ≤ β := hη.le.trans w333829
  have hmem : ∀ s ∈ w341811 η β a Δ, a ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ a + Δ :=
    fun s hs => (Finset.mem_filter.1 hs).2
  have hsub : w341811 η β a Δ ⊆ Finset.Icc ⌈a / η⌉₊ ⌊(a + Δ - β - η) / η⌋₊ := by
    intro s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.ceil_le.2 (by rw [div_le_iff₀ hη]; linarith)
    · exact Nat.le_floor (by rw [le_div_iff₀ hη]; linarith)
  have hcard : ((w341811 η β a Δ).card : ℝ) ≤ Δ / η := by
    calc ((w341811 η β a Δ).card : ℝ)
        ≤ ((Finset.Icc ⌈a / η⌉₊ ⌊(a + Δ - β - η) / η⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = ((⌊(a + Δ - β - η) / η⌋₊ + 1 - ⌈a / η⌉₊ : ℕ) : ℝ) := by rw [Nat.card_Icc]
      _ ≤ Δ / η := by
          rcases Nat.lt_or_ge ⌊(a + Δ - β - η) / η⌋₊ ⌈a / η⌉₊ with h | h
          · rw [Nat.sub_eq_zero_of_le h]
            simp only [Nat.cast_zero]
            exact div_nonneg (by linarith) hη.le
          · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
            have e1 : (⌊(a + Δ - β - η) / η⌋₊ : ℝ) ≤ (a + Δ - β - η) / η :=
              Nat.floor_le (div_nonneg (by linarith) hη.le)
            have e2 : a / η ≤ (⌈a / η⌉₊ : ℝ) := Nat.le_ceil _
            have w694113 : (a + Δ - β - η) / η + 1 - a / η = (Δ - β) / η := by field_simp; ring
            have w033666 : (Δ - β) / η ≤ Δ / η := div_le_div_of_nonneg_right (by linarith) hη.le
            linarith
  calc ∑ s ∈ w341811 η β a Δ, Real.exp ((s : ℝ) * η / 2)
      ≤ ∑ _s ∈ w341811 η β a Δ, Real.exp ((a + Δ) / 2) :=
        Finset.sum_le_sum fun s hs => Real.exp_le_exp.2 (by
          have := (hmem s hs).2; linarith)
    _ = (w341811 η β a Δ).card * Real.exp ((a + Δ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Δ / η * Real.exp ((a + Δ) / 2) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

end w920300.w124839.w058878
