import P.M20832

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.E.w735106 (w582906 w927159)

namespace w050178

theorem w002612 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    w927159 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold w927159 w582906
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem w035558 {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end w050178

open w050178 in
theorem w744756 : w744728 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ w795580 i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (w795580 i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (w927159 n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (w927159 n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          w035558 _ _ (w002612 n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (w795580 i))
      _ = (n + 1) * k ^ 3 := by ring

end w439130.w906888.w735106
