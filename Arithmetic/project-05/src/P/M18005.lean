module
public import P.M45519

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w822190

theorem w317307 (σ : Type) [Fintype σ] (g : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    (∀ q, v992012 g q → q ∈ s) ∧ s.card ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ Fintype.card σ) := by
  classical
  let mono : (σ → Fin (g + 1)) → σ →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  have hmono : Function.Injective mono := fun e e' h => funext fun i => Fin.ext (by
    simpa [mono] using DFunLike.congr_fun h i)
  let C := Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  let F : ((σ → Fin (g + 1)) → C) → MvPolynomial σ ℤ := fun c => ∑ e, monomial (mono e) (c e : ℤ)
  refine ⟨Finset.univ.image F, fun q hq => ?_, ?_⟩
  · have hc : ∀ a, q.coeff a ∈ C := fun a => by
      have h1 : (q.coeff a).natAbs ≤ 2 ^ g := by
        by_cases ha : a ∈ q.support
        · exact (Finset.single_le_sum (f := fun a => (q.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans hq.2
        · rw [notMem_support_iff.1 ha]; simp
      have h2 : |q.coeff a| ≤ 2 ^ g := by rw [← Int.natCast_natAbs]; exact_mod_cast h1
      simp only [C, Finset.mem_Icc]
      exact ⟨by linarith [neg_abs_le (q.coeff a)], by linarith [le_abs_self (q.coeff a)]⟩
    refine Finset.mem_image.2 ⟨fun e => ⟨q.coeff (mono e), hc _⟩, Finset.mem_univ _, ?_⟩
    ext m
    simp only [F, coeff_sum, coeff_monomial]
    by_cases hm : ∃ e, mono e = m
    · obtain ⟨e, rfl⟩ := hm
      rw [Finset.sum_eq_single e (fun e' _ w681963 => ite_eq_right fun h => w681963 (hmono h)) (fun h => absurd (Finset.mem_univ e) h),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun e _ => ite_eq_right fun h => hm ⟨e, h⟩]
      by_contra h0
      apply hm
      have hs : m ∈ q.support := mem_support_iff.2 (Ne.symm h0)
      have hle : ∀ i, m i ≤ g := fun i => by
        have h1 := le_totalDegree hs
        have h2 : m i ≤ m.sum fun _ e => e := by
          by_cases hi : i ∈ m.support
          · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _
        exact h2.trans (h1.trans hq.1)
      exact ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hle i)⟩, Finsupp.ext fun i => by simp [mono]⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    simp only [C, Int.card_Icc]
    congr 1
    have e : (2 : ℤ) ^ g + 1 - -2 ^ g = ((2 ^ (g + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast]

end w822190
end w387988.w430892
