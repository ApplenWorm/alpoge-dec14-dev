module

public import P.M44210
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

open Finset

theorem Int.w923959 {p : ℕ} (hp : p.Prime) {v : Fin 2 → ℤ}
    (w573381 : ¬((p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1)) (x : Fin 2 → ℤ) :
    (∃ k : ℤ, ∀ i, (p : ℤ) ∣ x i - k * v i) ↔ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0 := by
  classical
  have := Fact.mk hp
  constructor
  · rintro ⟨k, hk⟩
    have h := dvd_sub ((hk 0).mul_right (v 1)) ((hk 1).mul_right (v 0))
    convert h using 1
    ring
  · intro hx
    have hx' : ((x 0 : ZMod p) * v 1 - x 1 * v 0) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x 0 * v 1 - x 1 * v 0) p).mpr hx
      push_cast at this
      exact this
    have hv' : (v 0 : ZMod p) ≠ 0 ∨ (v 1 : ZMod p) ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact w573381 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc.1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc.2⟩
    have key : ∀ w : ZMod p, (∀ i, (x i : ZMod p) - w * v i = 0) →
        ∃ k : ℤ, ∀ i, (p : ℤ) ∣ x i - k * v i := by
      intro w hw
      refine ⟨(w.val : ℤ), fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hw i
    rcases hv' with h0 | h1
    · refine key ((x 0 : ZMod p) * (v 0 : ZMod p)⁻¹) ?_
      have hinv : (v 0 : ZMod p) * (v 0 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h0
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        linear_combination (-(x 0 : ZMod p)) * hinv
      · simp only [Fin.mk_one, Fin.isValue]
        linear_combination (-(x 1 : ZMod p)) * hinv - (v 0 : ZMod p)⁻¹ * hx'
    · refine key ((x 1 : ZMod p) * (v 1 : ZMod p)⁻¹) ?_
      have hinv : (v 1 : ZMod p) * (v 1 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h1
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        linear_combination (-(x 0 : ZMod p)) * hinv + (v 1 : ZMod p)⁻¹ * hx'
      · simp only [Fin.mk_one, Fin.isValue]
        linear_combination (-(x 1 : ZMod p)) * hinv

theorem Int.w165703 {p : ℕ} (hp : p.Prime) (v : Fin 2 → ℤ)
    (U : Fin 2 → ℕ) :
    (U 0 + 1) * (U 1 + 1) ≤
      p * #{x ∈ Fintype.piFinset (fun i => Icc (-(U i : ℤ)) (U i)) |
        (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0} := by
  classical
  have := Fact.mk hp
  let f : (Fin 2 → ℤ) →+ ZMod p :=
    AddMonoidHom.mk' (fun x => ((x 0 * v 1 - x 1 * v 0 : ℤ) : ZMod p)) (by
      intro a b
      simp only [Pi.add_apply]
      push_cast
      ring)
  have hmem : ∀ x, x ∈ f.ker ↔ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0 := fun x => by
    rw [AddMonoidHom.mem_ker]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ p
  have w219502 : f.ker.index ≤ p := by
    rw [AddSubgroup.index_ker]
    calc Nat.card (Set.range f) ≤ Nat.card (ZMod p) := Finite.card_subtype_le _
      _ = p := Nat.card_zmod p
  have : f.ker.FiniteIndex := ⟨by
    rw [AddSubgroup.index_ker]
    exact Nat.card_pos.ne'⟩
  have key := AddSubgroup.w313233 f.ker U
  rw [Fin.prod_univ_two] at key
  rw [Finset.filter_congr (fun x _ => hmem x)] at key
  exact key.trans (Nat.mul_le_mul_right _ w219502)

theorem Int.w301804 {p : ℕ} (hp : p.Prime)
    (v : Fin 2 → ℤ) (U : Fin 2 → ℕ) :
    (U 0 + 1) * (U 1 + 1) ≤
      p * (#{x ∈ Fintype.piFinset (fun i => Icc (-(U i : ℤ)) (U i)) |
        x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0} + 1) := by
  classical
  have h : ∀ s : Finset (Fin 2 → ℤ), #{x ∈ s | (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0} ≤
      #{x ∈ s | x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0} + 1 := by
    intro s
    calc _ ≤ #(insert 0 {x ∈ s | x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0}) := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx
          rw [mem_insert, mem_filter]
          by_cases h0 : x = 0
          · exact Or.inl h0
          · exact Or.inr ⟨hx.1, h0, hx.2⟩
      _ ≤ _ := card_insert_le _ _
  exact (Int.w165703 hp v U).trans
    (Nat.mul_le_mul_left _ (h _))
