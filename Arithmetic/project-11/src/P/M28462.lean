import Q.M31110

section

noncomputable section

namespace w403962.w820376.v758221

namespace w031176

open MvPolynomial w548559

section w397142

def w719803 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then w719803 step k else 0) j
termination_by j

theorem w615627 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (w424931 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    w719803 step j = step (w719803 step) j := by
  rw [w719803]
  exact w424931 _ _ _ fun k hk => by simp [hk]

end w397142

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem w585398 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem w599059 {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (v463352.v159054 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end w031176

end w403962.w820376.v758221
