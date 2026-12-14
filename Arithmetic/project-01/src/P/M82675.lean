module
public import P.M56690
public import Q.M54411

@[expose] public section

noncomputable section
namespace w439130.w966260.w279396
open w548559 w439130.w966260.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w289134 {n : ℕ} (a x : WittVector p S) (hx : w582300.Z n x) {j : ℕ} (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem w658459 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) : w582300.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact w582300.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem w544166 (n : ℕ) (D : WittVector p S) :
    D * w588920 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : w588920 n D = ∑ k ∈ Finset.range n, (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold w588920
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0))) (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end w439130.w966260.w279396

open w439130.w966260.w279396 in
theorem w439130.w966260.w279396.w187048 : w439130.w966260.w279396.w126998 := by
  intro p _ S _ _ n D j hj
  rw [w544166, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine w289134 _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using w548559.w582300.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (w658459 hE n)
