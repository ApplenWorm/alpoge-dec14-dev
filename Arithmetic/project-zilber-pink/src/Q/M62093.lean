module
public import Q.M63779
public import Q.M28486
public import Q.M85062
public import Q.M77866
public import Q.M63624

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w683905

theorem w890324 {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : w821299 (w765952 p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hp0 : 0 < p := by omega
  obtain ⟨H₀, w004413⟩ := exists_rename_eq_of_vars_subset_range H _ (Prod.mk_left_injective 0)
    fun v w573381 => by
      obtain ⟨d, hd, w624778⟩ := (mem_vars_iff_mem_support v).1 w573381
      have h1 := Finsupp.le_weight_of_ne_zero' (w765952 p) (Finsupp.mem_support_iff.1 w624778)
      refine ⟨v.1, Prod.ext rfl (by_contra fun h => ?_)⟩
      have := Nat.le_self_pow (Ne.symm h) p
      have := hH d hd
      simp only [w765952] at h1
      omega
  refine ⟨H₀, w004413, le_trans (b := H.totalDegree) ?_
    (Finset.sup_le fun a ha => (Finset.sum_le_sum fun v _ => ?_).trans (hH a ha))⟩
  · simpa [← w004413, rename_rename, Function.comp_def, ← Function.id_def] using
      totalDegree_rename_le Prod.fst H
  · simpa [w765952] using Nat.le_mul_of_pos_right (a v) (pow_pos hp0 v.2)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end w683905
open w683905

end w548559
