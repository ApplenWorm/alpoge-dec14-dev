module
public import P.M22064

@[expose] public section

namespace w387988.w007212

private theorem w189021 (m k : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j i, g (m * j + i) = g i) :
    ∑ i ∈ Finset.range (m * k), g i = k * ∑ i ∈ Finset.range m, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [hg k]
    push_cast
    ring

private theorem w190104 (m j i : ℕ) : ((m * j + i : ℕ) : ℤ) ≡ i [ZMOD m] :=
  Int.modEq_iff_dvd.2 ⟨-(j : ℤ), by push_cast; ring⟩

theorem w943930 : w804859 := by
  intro m k l φ hφ
  have inner (a : ℤ) : ∑ b ∈ Finset.range (m * l), φ a b = l * ∑ b ∈ Finset.range m, φ a b :=
    w189021 m l (fun b => φ a b)
      fun j i => hφ _ _ _ _ rfl (w190104 m j i)
  simp only [inner, ← Finset.mul_sum]
  rw [w189021 m k (fun a => ∑ b ∈ Finset.range m, φ a b)
    fun j i => Finset.sum_congr rfl fun b _ => hφ _ _ _ _ (w190104 m j i) rfl]
  ring

end w387988.w007212
