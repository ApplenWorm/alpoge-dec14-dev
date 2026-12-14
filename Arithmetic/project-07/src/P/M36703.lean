module
public import P.M56130

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial

namespace w079836

theorem w638946 {R : Type*} [CommRing R] {p : R[X]} {n : ℕ} (r : R)
    (hp : p.natDegree ≤ n) : (taylor r p).coeff n = p.coeff n := by
  rcases hp.lt_or_eq with hlt | rfl
  · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  · have := leadingCoeff_taylor (f := p) (r := r)
    rwa [leadingCoeff, leadingCoeff, natDegree_taylor] at this

theorem w475892 {R : Type*} [CommRing R] (f g : R[X]) (r : R) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    resultant (taylor r f) (taylor r g) m n = resultant f g m n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h := resultant_taylor f g r
  rw [natDegree_taylor, natDegree_taylor] at h
  rw [resultant_add_left_deg _ _ _ _ _ (natDegree_taylor f r).le,
    resultant_add_right_deg _ _ _ _ _ (natDegree_taylor g r).le, h,
    resultant_add_left_deg _ _ _ _ _ le_rfl, resultant_add_right_deg _ _ _ _ _ le_rfl,
    w638946 r le_rfl, w638946 r (Nat.le_add_right _ _)]

variable {k : Type} [Field k] {g : ℕ}

theorem w459598 (v : Fin g → k) {H : MvPolynomial (Fin g) k} {n : ℕ} (hH : H.totalDegree ≤ n) :
    (w630355 v H).natDegree ≤ n := by
  rw [w630355, MvPolynomial.aeval_def, MvPolynomial.eval₂]
  apply (natDegree_sum_le _ _).trans
  apply Finset.sup_le
  intro d hd
  simp only [Function.comp_apply, Polynomial.algebraMap_apply]
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  have hsum : ∑ i ∈ d.support, d i * 1 ≤ n := by
    simp only [mul_one]
    exact le_trans (Finset.le_sup (f := fun s : Fin g →₀ ℕ => ∑ i ∈ s.support, s i) hd) hH
  refine (Finset.sum_le_sum fun i _ => ?_).trans hsum
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem w288198 (v w : Fin g → k) (H : MvPolynomial (Fin g) k) :
    (w630355 v H).map (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (w i)).toRingHom =
      w630355 v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [w630355]
  | add p q hp hq =>
    simp only [w630355, map_add, Polynomial.map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [w630355, map_mul, Polynomial.map_mul] at hp ⊢
    rw [hp]
    congr 1
    simp only [map_add, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq]
    exact add_right_comm _ _ _

theorem w613663 (v : Fin g → k) (c : k) (H : MvPolynomial (Fin g) k) :
    w630355 v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((c • v) i)) H) =
      taylor (MvPolynomial.C c) (w630355 v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [w630355]
  | add p q hp hq =>
    simp only [w630355, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [w630355, map_mul] at hp ⊢
    rw [hp, taylor_mul]
    congr 1
    simp only [map_add, map_mul, taylor_mul, taylor_X, taylor_C, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Pi.smul_apply, smul_eq_mul]
    ring

end w079836

open w079836 in
theorem w378097 : w079836 := by
  intro k _ g n v H₁ H₂ h₁ h₂
  have w428092 : ∀ w : Fin g → k, MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i))
      (w056944 n v H₁ H₂) = resultant
        (w630355 v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H₁))
        (w630355 v (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H₂)) n n := by
    intro w
    rw [← w288198, ← w288198, resultant_map_map]
    rfl
  refine ⟨fun c => ?_, fun w hw₁ hw₂ => ?_⟩
  · rw [w031826, w428092, w613663, w613663]
    exact w475892 _ _ _ (w459598 v h₁.totalDegree_le)
      (w459598 v h₂.totalDegree_le)
  · rw [w031826, w428092]
    rw [w031826] at hw₁ hw₂
    rw [hw₁, hw₂]
    rfl

end w439130.w843312
