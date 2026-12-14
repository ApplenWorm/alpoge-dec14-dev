import P.M91954
import P.M83368

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w542086 : w099034 := by
  intro g A hg hs
  obtain ⟨t, N, hN⟩ := w649057 g A hg hs
  have split : ∀ (j : ℕ) (z : ℂ[X]), ∃ z', (X - C t) ^ j * z =
      z.eval t • (X - C t) ^ j + (X - C t) ^ (j + 1) * z' := fun j z => by
    obtain ⟨z', hz'⟩ := X_sub_C_dvd_sub_C_eval (a := t) (p := z)
    exact ⟨z', by rw [smul_eq_C_mul]; linear_combination (X - C t) ^ j * hz'⟩
  have key : ∀ n j, 2 * g ≤ j → N ≤ j + n → ∀ z, (X - C t) ^ j * z ∈ A := by
    intro n
    induction n with
    | zero =>
      intro j _ h z
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ j from h)
      rw [pow_add, mul_assoc]
      exact hN _
    | succ n ih =>
      intro j hj h z
      have ih' := ih (j + 1) (by omega) (by omega)
      obtain ⟨y, hyA, hy0, w931535⟩ := w338951 g A hg t j hj
      obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd y hy0 t
      rw [w931535] at hq
      rw [dvd_iff_isRoot, IsRoot.def] at hdvd
      obtain ⟨q', hq'⟩ := split j q
      have h1 : q.eval t • (X - C t) ^ j ∈ A := by
        rw [eq_sub_of_add_eq hq'.symm, ← hq]
        exact sub_mem hyA (ih' _)
      have h2 : (X - C t) ^ j ∈ A := by
        have := A.smul_mem h1 (q.eval t)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hdvd, one_smul] at this
      obtain ⟨z', hz'⟩ := split j z
      rw [hz']
      exact add_mem (A.smul_mem h2 _) (ih' _)
  exact ⟨t, fun j hj => by simpa using key N j hj (by omega) 1⟩

end w439130.w705092.w742786
