import P.M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ : ℕ}

theorem w060579.w153105 (h : w060579 A γ) {j : ℕ} (hj : 2 * γ ≤ j) : ∃ y ∈ A, w371391 j y := by
  by_contra w713276
  set G := {i : ℕ | ∀ y ∈ A, y.order ≠ -i}
  have hsub : (Finset.range (j + 1) : Set ℕ) ⊆ G ∪ (fun i => j - i) '' G := fun i hi => by
    have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    by_contra hmem
    rw [mem_union, not_or] at hmem
    obtain ⟨y, hy, hy'⟩ := not_not.1 (mt w549443.2 hmem.1)
    obtain ⟨z, hz, hz'⟩ := not_not.1 (mt (w549443 (j := j - i)).2 fun e => hmem.2 ⟨j - i, e, Nat.sub_sub_self hi'⟩)
    exact w713276 ⟨y * z, mul_mem hy hz, Nat.add_sub_cancel' hi' ▸ hy'.mul hz'⟩
  have hle := (encard_le_encard hsub).trans ((encard_union_le _ _).trans (add_le_add le_rfl (encard_image_le _ _)))
  rw [encard_coe_eq_coe_finsetCard, Finset.card_range, h.2, ← Nat.cast_add, Nat.cast_le] at hle
  omega

private theorem w813767 {m : ℕ} (h : ∀ j ≥ m, ∃ y ∈ A, w371391 j y) (y : ℂ⸨X⸩) :
    ∃ y' ∈ A, w523920 (m - 1) (y - y') := by
  obtain ⟨n, hn⟩ := w529827 y
  replace hn : w523920 ((m + (n + 1) : ℕ) - 1) y := hn.mono (by omega)
  generalize n + 1 = l at hn
  induction l generalizing y with
  | zero => exact ⟨0, zero_mem _, by simpa using hn⟩
  | succ l ih =>
    obtain ⟨z, hz, hz'⟩ := h (m + l) (by omega)
    obtain ⟨w, hw, hw'⟩ := ih _ (hz'.w283871 (hn.mono (by omega)))
    exact ⟨_, add_mem (v944768 _ hz) hw, sub_sub y _ w ▸ hw'⟩

theorem w060579.w013197 (h : w060579 A γ) (y : ℂ⸨X⸩) : ∃ y' ∈ A, w523920 (2 * γ - 1) (y - y') := by
  exact_mod_cast w813767 (fun _ => h.w153105) y

theorem w060579.w070944 (h : w060579 A 0) : ∃ T, w371391 1 T ∧ A = Algebra.adjoin ℂ {T} := by
  obtain ⟨T, hT, hT'⟩ := h.w153105 (j := 1) (by omega)
  have hle : Algebra.adjoin ℂ {T} ≤ A := Algebra.adjoin_le (singleton_subset_iff.2 hT)
  refine ⟨T, hT', le_antisymm (fun y hy => ?_) hle⟩
  obtain ⟨z, hz, hz'⟩ := w813767 (A := Algebra.adjoin ℂ {T}) (m := 0)
    (fun j _ => ⟨T ^ j, pow_mem (Algebra.self_mem_adjoin_singleton ℂ T) j, by simpa using hT'.pow j⟩) y
  rwa [sub_eq_zero.1 (h.v500185 (sub_mem hy (hle hz)) (by simpa using hz'))]

end w439130.w705092.w742786
