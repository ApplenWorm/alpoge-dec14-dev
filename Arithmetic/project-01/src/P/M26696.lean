import Mathlib

namespace w295547

theorem w605092 {G X : Type} [Group G] (H : Subgroup G) (T : Set G) (c : G → X)
    (hc : ∀ g g', c g = c g' → g' * g⁻¹ ∈ H) (hH : ∀ u ∈ H, ∀ g, c (u * g) = c g) (C : Finset X) (n : ℕ) (g : ℕ → G)
    (h : ∀ i ≤ n, c (g i) ∈ C) (s : ∀ i < n, (g i)⁻¹ * g (i + 1) ∈ T) :
    ∃ u ∈ H, ∃ l : List G, l.length ≤ C.card ∧ (∀ x ∈ l, x ∈ T) ∧ g n = u * g 0 * l.prod := by
  induction n using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  by_cases hn : n ≤ C.card
  · refine ⟨1, H.one_mem, (List.range n).map fun i => (g i)⁻¹ * g (i + 1), by simpa using hn, fun x hx => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact s i (List.mem_range.1 hi)
    · clear ih hn h s
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ← mul_assoc, ← ih]; simp
  obtain ⟨i, d, hd, hi, e⟩ : ∃ i d, 0 < d ∧ i + d ≤ n ∧ c (g i) = c (g (i + d)) := by
    obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (n + 1))
      (t := C) (by simp only [Finset.card_range]; omega) (f := fun i => c (g i))
      fun i hi => h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with k | k
    · exact ⟨i, j - i, by omega, by omega, by rwa [Nat.add_sub_cancel' k.le]⟩
    · exact ⟨j, i - j, by omega, by omega, by rw [Nat.add_sub_cancel' k.le, e]⟩
  have hu := hc _ _ e
  let p : ℕ → G := fun k => if k ≤ i then g (i + d) * (g i)⁻¹ * g k else g (k + d)
  have p₁ : ∀ k ≤ i, p k = g (i + d) * (g i)⁻¹ * g k := fun k hk => ite_eq_left hk
  have p₂ : ∀ k, i ≤ k → p k = g (k + d) := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · rw [p₁ _ le_rfl, inv_mul_cancel_right]
    · exact ite_eq_right hk.not_ge
  obtain ⟨u, hu', l, h₁, h₂, h₃⟩ := ih (n - d) (by omega) p
    (fun k hk => by
      rcases le_total k i with hki | hki
      · rw [p₁ k hki, hH _ hu]
        exact h k (by omega)
      · rw [p₂ k hki]
        exact h _ (by omega))
    fun k hk => by
      rcases lt_or_ge k i with hki | hki
      · rw [p₁ k hki.le, p₁ _ hki, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact s k (by omega)
      · rw [p₂ k hki, p₂ _ (by omega), Nat.add_right_comm]
        exact s _ (by omega)
  rw [p₂ _ (by omega), p₁ 0 (Nat.zero_le i), Nat.sub_add_cancel (by omega), ← mul_assoc] at h₃
  exact ⟨_, H.mul_mem hu' hu, l, h₁, h₂, h₃⟩

end w295547
