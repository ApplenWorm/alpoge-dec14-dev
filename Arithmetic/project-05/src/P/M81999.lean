module
public import P.M43982

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w000119

namespace w641451

theorem w905706 {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def w512744 (r m : ℕ) (y : w667447 r) : v973332 (w049505 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem w228957 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r) :
    w569591 p K r m y = X (w512744 r m y) ^ p ^ m := by
  simp only [w569591, w199037, aeval_X, w317477, WittVector.coeff_mk, w512744, w049505, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end w641451

open w641451 in
theorem w685606 : w641451 := by
  intro p _ K _ r m n y N Q hy hQ
  have w573381 : Function.Injective fun j => w512744 r m (y j) := fun i j h =>
    hy (congrArg (fun v : v973332 (w049505 r m) => v.1.1) h)
  have w462571 : ∀ j, w569591 p K r m (y j) ^ N j = monomial (Finsupp.single (w512744 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [w228957, ← pow_mul, X_pow_eq_monomial]
  have w728137 : (∏ j, w569591 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (w512744 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [w462571, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, w728137, w905706]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, w512744 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (w573381 h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, w462571, w905706] at hj
    simpa using hj a ha (w512744 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end w439130.w000119.w851393
