module
public import P.M21340

@[expose] public section

noncomputable section
namespace w439130.w979832.w041480
open w439130.w979832 w439130.w979832.w483981

namespace w475422

theorem w238404 (x : Fin 4 → ℤ) (i : Fin 4) : x i ^ 2 ≤ w248526 x := by
  unfold w248526 dotProduct
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

theorem w939076 {B : ℕ} {x : Fin 4 → ℤ} (h : w248526 x ≤ B) (i : Fin 4) :
    |(x i : ℝ)| ≤ Real.sqrt B := by
  apply Real.abs_le_sqrt
  exact_mod_cast (w238404 x i).trans h

theorem w789035 (y : Fin 4 → ℤ) : y = w013086 y • w008284 y := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, w008284]
  exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm

theorem w432438 {S : Set (Fin 4 → ℤ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ hS : S.Finite, (hS.toFinset.card : ℝ) ≤ c) : (S.ncard : ℝ) ≤ c := by
  by_cases hS : S.Finite
  · rw [Set.ncard_eq_toFinset_card S hS]
    exact h hS
  · rw [Set.Infinite.ncard hS]
    simpa using hc

theorem w474687 {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 1 ≤ B) :
    Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) ≤ B ^ ε := by
  have hn : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℕ) + 1 := by positivity
  have w354342 : 1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ) ≤ ε := by
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at hn
    nlinarith
  have hsq : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ))
      ≤ B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by positivity)
    _ ≤ B ^ ε := Real.rpow_le_rpow_of_exponent_le hB w354342

end w475422

open w475422 in
theorem w425035 : w475422 := by
  intro K hK ε hε B e z hB he heB w552476
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine w432438 (by positivity) fun hS => ?_
  rcases hS.toFinset.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, -, h₁, h₂, -, -, -⟩ := hS.mem_toFinset.mp hy₀
  have w134867 : e ⬝ᵥ z = 0 := by
    have : e ⬝ᵥ z = e ⬝ᵥ y₀ + e ⬝ᵥ (z - y₀) := by rw [← dotProduct_add, add_sub_cancel]
    rw [this, h₁, h₂, add_zero]
  have hX : (1 : ℝ) ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB'
  have hT := hK ⌈1 / ε⌉₊ (Real.sqrt B) hX e z hS.toFinset he w134867
    (fun i => ⟨w939076 heB i, w939076 w552476 i⟩) (fun y hy => by
      obtain ⟨-, -, hy₁, -, w731926, w962612, -⟩ := hS.mem_toFinset.mp hy
      exact ⟨hy₁, w731926, w013086 y, w008284 y, w789035 y, w962612⟩)
  exact hT.trans (mul_le_mul_of_nonneg_left (w474687 hε hB') (Nat.cast_nonneg _))

end w439130.w979832.w041480
