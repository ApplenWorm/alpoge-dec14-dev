module
public import P.M82328

@[expose] public section

noncomputable section

namespace w387988

open w351061

theorem w767317 (hF : w819816) (W N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ s : Finset ℕ, s ⊆ Finset.range W → s.card = N → ∀ a b : ℕ, 0 < a → 0 < b →
      a.Coprime b → c * max (a : ℝ) (b : ℝ) ^ ((N : ℝ) - 2 - ε) ≤ (w856042 (∏ t ∈ s, (a + t * b)) : ℝ) := by
  classical
  have key : ∀ s : Finset ℕ, ∃ c > (0 : ℝ), ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      c * max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - ε) ≤ (w856042 (∏ t ∈ s, (a + t * b)) : ℝ) := by
    intro s
    obtain ⟨c, hc, h⟩ := hF _ (w524575 s) ε hε
    refine ⟨c, hc, fun a b ha _ hab => ?_⟩
    have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
      push_cast; rfl
    have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
      Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
    have w713276 : w808530 (∏ t ∈ s, (Polynomial.X + Polynomial.C (t : ℤ))) a b ≠ 0 := by
      rw [w683307, hcast]
      exact_mod_cast hpos.ne'
    have hb := h a b hcop w713276
    rw [w543847, w683307, hcast, Int.natAbs_natCast] at hb
    simpa using hb
  choose c hc h using key
  have hmem : ∀ s : Finset ℕ, s ⊆ Finset.range W → s.card = N →
      s ∈ (Finset.range W).powerset.filter (fun s => s.card = N) := fun s hs hcard => by
    simp [Finset.mem_filter, Finset.mem_powerset, hs, hcard]
  rcases ((Finset.range W).powerset.filter (fun s => s.card = N)).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun s hs hcard => ?_⟩
    have hsS := hmem s hs hcard
    simp [hS] at hsS
  · refine ⟨_, (Finset.lt_inf'_iff hS).2 fun s _ => hc s, fun s hs hcard a b ha hb hab => ?_⟩
    have hle : _ ≤ c s := Finset.inf'_le c (hmem s hs hcard)
    have w462571 : 0 ≤ max (a : ℝ) (b : ℝ) ^ ((N : ℝ) - 2 - ε) :=
      Real.rpow_nonneg (le_max_of_le_left (Nat.cast_nonneg a)) _
    calc _ ≤ c s * max (a : ℝ) (b : ℝ) ^ ((N : ℝ) - 2 - ε) := mul_le_mul_of_nonneg_right hle w462571
      _ ≤ _ := by rw [← hcard]; exact h s a b ha hb hab

end w387988
