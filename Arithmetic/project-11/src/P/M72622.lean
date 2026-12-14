import P.M14500
import Q.M54411

noncomputable section

namespace w403962

open w357961.w560388.w846893.w711854 (w763967)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def w426249 (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

theorem w744174 (n : ℕ) (D : WittVector p S) :
    D * w426249 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
    (WittVector.teichmuller p (D.coeff 0)) n
  have e : w426249 n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
        WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) :=
    Finset.sum_congr rfl fun k _ => by rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]; ring
  rw [e]
  linear_combination (-1 : WittVector p S) * h

private theorem w704814 (D : WittVector p S) :
    (-(D - WittVector.teichmuller p (D.coeff 0))).coeff 0 = 0 := by
  change WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
  rw [map_neg, map_sub]
  change -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]

private theorem w893244 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0)
    {n j : ℕ} (hj : j < n) : (E ^ n).coeff j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact w548559.w582300.Z.mul (fun i hi => ih hi) (fun i hi => by rwa [Nat.lt_one_iff.1 hi]) j hj

theorem w287405 [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * w426249 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) = 0 := by
    rw [← map_zero (WittVector.truncate n)]
    exact w763967.2 fun j hj => by
      rw [WittVector.zero_coeff]
      exact w893244 (w704814 D) hj
  rw [w744174, map_sub, hz, sub_zero]

theorem w906923 [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ} (hj : j < n) :
    (D * w426249 n D).coeff j = (WittVector.teichmuller p (D.coeff 0) ^ n).coeff j :=
  w763967.1 (w287405 n D) j hj

theorem w807089 {S' : Type} [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (w426249 n D) = w426249 n (WittVector.map f D) := by
  simp only [w426249, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
    WittVector.map_teichmuller, WittVector.map_coeff]

theorem w409563 {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (w426249 n D) = WittVector.truncate m (w426249 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := w763967.1 h 0 hm
  simp only [w426249, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem w076990 {Φ : w548559.w560912 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : w548559.w265716 Φ 1 m D) : w548559.w265716 Φ ((n : ℤ) - 1) m (w426249 n D) := by
  have ht : w548559.w265716 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) :=
    w548559.w265716.w742607 (by simpa using hD 0 (Nat.zero_le _))
  have hs : w548559.w265716 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.v480196
  refine w548559.w265716.v078602 fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  exact (((w548559.w265716.v122109.v480196.pow k).mul (ht.pow (n - 1 - k))).mul (hs.pow k)).v712382 (by omega)

end w403962
