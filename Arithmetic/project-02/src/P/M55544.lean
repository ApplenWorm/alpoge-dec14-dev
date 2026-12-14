import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w606838 : w783753 := by
  intro hQ hD hF hB hS hO k F _ _ _ _ X hs j hj
  have hg : 2 ≤ w236986 k F := by omega
  obtain ⟨Q⟩ := hQ k F X
  obtain ⟨Δ, hΔ, -⟩ := hD k F X hg Q
  obtain ⟨h0, h1⟩ := hF k F X hg Q hs Δ hΔ
  obtain ⟨j₀, w095346, hle, h1⟩ := h1 j hj
  choose c hc using fun i => hB k F X 24 i hg
  obtain ⟨c₀, hc₀, hb⟩ : ∃ c₀ : ℕ, 22 ≤ c₀ ∧ ∀ i ≤ j₀, w179268 X c₀ 24 i := by
    refine ⟨22 + ∑ i ∈ Finset.range (j₀ + 1), (c i).toNat, by omega, fun i hi => hc i _ ?_⟩
    have := Finset.single_le_sum (f := fun i => (c i).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega : i < j₀ + 1))
    omega
  have hg' : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
  have hle' : (j₀ : ℤ) + 6 ≤ 6 * w236986 k F := by exact_mod_cast hle
  have key : ∀ n i : ℕ, i ≤ (n + 1) * j₀ → w179268 X (12 * n + c₀) (12 * n + 24) i := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      have step : ∀ i i' : ℕ, i ≤ (n + 1) * j₀ → Q.v810589 Δ 12 12 i' →
          w179268 X (12 * (n + 1 : ℕ) + c₀) (12 * (n + 1 : ℕ) + 24) (i + i') := by
        intro i i' hi hf
        have hi' : (i : ℤ) ≤ (n + 1) * j₀ := by exact_mod_cast hi
        have hn : (0 : ℤ) ≤ n := by positivity
        have := hS k F X hg Q Δ hΔ _ _ 12 12 i i' (by omega) (by nlinarith) hf (ih i hi)
        convert this using 1 <;> push_cast <;> ring
      intro i hi
      by_cases h : i ≤ (n + 1) * j₀
      · exact step i 0 h h0
      · have e : (n + 1 + 1) * j₀ = (n + 1) * j₀ + j₀ := by ring
        have e' : j₀ ≤ (n + 1) * j₀ := Nat.le_mul_of_pos_left _ (by omega)
        have := step (i - j₀) j₀ (by omega) h1
        rwa [Nat.sub_add_cancel (by omega)] at this
  refine ⟨j₀, w095346, c₀ + 2, by omega, fun n i hi => ?_⟩
  have hi' : (i : ℤ) < n * j₀ := by exact_mod_cast hi
  have hn : (0 : ℤ) ≤ n := by positivity
  have e : (n + 1) * j₀ = n * j₀ + j₀ := by ring
  have := hO k F X _ _ i hg (by nlinarith) (key n (i + 1) (by omega))
  convert this using 1 <;> push_cast <;> ring

end w439130.w902588.v878938
