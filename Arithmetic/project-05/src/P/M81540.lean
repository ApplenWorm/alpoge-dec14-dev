module
public import P.M23403

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w160055

theorem w328938 (z : ℕ) : 1 ≤ w920495 z :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (primorial_pos z).ne')

theorem w775778 (f : ℤ[X]) (z X : ℕ) :
    ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % w920495 z ∈ v124596 f z}.card : ℝ) =
      ∑ a ∈ v124596 f z,
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % w920495 z = a % w920495 z}.card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· % w920495 z)) (t := v124596 f z)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have w468052 : a % w920495 z = a :=
    Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  congr 2
  ext p
  simp only [Finset.mem_filter, w468052]
  constructor
  · rintro ⟨⟨hp, hpr, -⟩, h⟩
    exact ⟨hp, hpr, h⟩
  · rintro ⟨hp, hpr, h⟩
    exact ⟨⟨hp, hpr, by rw [h]; exact ha⟩, h⟩

end w160055

theorem w088316 : w160055 := by
  intro w830237 f z
  have hQ := w160055.w328938 z
  have hlim : Filter.Tendsto (fun X : ℕ => ∑ a ∈ v124596 f z,
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % w920495 z = a % w920495 z}.card : ℝ) *
        Real.log X / X)
      Filter.atTop (nhds (∑ _a ∈ v124596 f z, 1 / ((w920495 z).totient : ℝ))) :=
    tendsto_finsetSum _ fun a ha => w830237 _ a hQ (Finset.mem_filter.mp ha).2.1
  have hsum : ∑ _a ∈ v124596 f z, 1 / ((w920495 z).totient : ℝ) = w266493 f z := by
    rw [Finset.sum_const, nsmul_eq_mul, w266493, mul_one_div]
  rw [← hsum]
  refine hlim.congr fun X => ?_
  rw [w160055.w775778, Finset.sum_mul, Finset.sum_div]

end w439130.w859866
