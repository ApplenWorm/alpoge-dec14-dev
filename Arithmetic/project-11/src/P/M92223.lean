import P.M02608

noncomputable section

namespace w403962.w506519

open MvPolynomial w548559

variable (p : ℕ)

section Twist

variable {R : Type} [CommRing R] {s m : ℕ}

private theorem w695647 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) =
      ∏ i, ξ i ^ Finsupp.weight (w759676.w272743 p i) b := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [w759676.w272743, Ne.symm hi]) (by simp)]
  simp [w759676.w272743, ← pow_mul, mul_comm]

private theorem w539741 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (w759676.w272743 p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc, ← w695647]
  simp only [mul_pow, Finsupp.prod, map_prod, map_pow, Finset.prod_mul_distrib]

private theorem w474414 (ξ : Fin s → R) (Q : w759676.w049458 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (w759676.w272743 p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, coeff_sum, w539741, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

private theorem w476678 {A : Type} [CommRing A] (ξ w005195 : Fin s → R)
    (hξ : ∀ i, ξ i * w005195 i = 1) (f : R →+* A) (x : Fin s × Fin m → A)
    (Q : w759676.w049458 R s m) :
    eval₂ f (fun v => x v * f (w005195 v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) =
      eval₂ f x Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, aeval_X, eval₂_mul, hP, eval₂_mul, eval₂_C, eval₂_X, mul_left_comm (f _), map_pow,
      ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one, eval₂_mul, eval₂_X]

private theorem w529295 {K : Type} [Field K] [Algebra K R] {H : ℕ}
    (Φ : w759676.w440855 K R s H) {ξ w005195 : R} (hξ : ξ * w005195 = 1) (h₁ : ξ ∈ Φ.space 1) (h₂ :
        w005195 ∈ Φ.space 1)
    {N d e : ℕ} (hle : d ≤ N + e) (w112245 : N ≤ d + e) : w005195 ^ N * ξ ^ d ∈ Φ.space e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm w005195, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (w992719 Φ h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm w005195, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (w992719 Φ h₂ k)

end Twist

variable [Fact p.Prime]

def w883176 {R : Type} [CommRing R] {s m : ℕ} (ξ w005195 : Fin s → R) (N : ℕ)
    (Q : w759676.w049458 R s m) : w759676.w049458 R s m :=
  C ((∏ i, w005195 i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

omit [Fact p.Prime] in
private theorem w626151 {R : Type} [CommRing R] {s m : ℕ} (ξ w005195 : Fin s → R) (N : ℕ)
    (Q : w759676.w049458 R s m) (b : Fin s × Fin m →₀ ℕ) :
    (w883176 p ξ w005195 N Q).coeff b =
      (∏ i, w005195 i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (w759676.w272743 p i) b) := by
  rw [w883176, coeff_C_mul, w474414]

variable {p} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem w483055 {s H m l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : w759676.w440855 K R s H) (ξ w005195 : Fin s → R) (Q : w759676.w049458 R s m)
    (hξ : ∀ i, ξ i * w005195 i = 1 ∧ ξ i ∈ Φ.space 1 ∧ w005195 i ∈ Φ.space 1)
    (w800729 : ∀ b ∈ Q.support, v448075 p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    w821299 (w759676.w087422 p) w₀ (w883176 p ξ w005195 (l * p ^ m) Q) ∧
      (∀ b, (w883176 p ξ w005195 (l * p ^ m) Q).coeff b ∈ Φ.space (D + s * c * p ^ m)) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
        f (∏ i, ξ i) ^ (l * p ^ m) *
          eval₂ f (fun v => x v * f (w005195 v.1) ^ p ^ ((v.2 : ℕ) + 1))
            (w883176 p ξ w005195 (l * p ^ m) Q) := by
  refine ⟨fun b hb => ?_, fun b => ?_, fun A _ f x => ?_⟩
  · rw [mem_support_iff, w626151] at hb
    exact (w800729 b (mem_support_iff.mpr fun h => hb (by rw [h, zero_mul, mul_zero]))).2.1
  · rw [w626151]
    by_cases hb : b ∈ Q.support
    · rw [← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
      refine Φ.mono (le_of_eq (by simp [mul_assoc])) (Φ.mul_mem (hD b)
        (w792247 Φ Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      have hi := abs_le.mp ((w800729 b hb).1 i)
      exact w529295 Φ (hξ i).1 (hξ i).2.1 (hξ i).2.2 (by zify; linarith)
        (by zify; linarith)
    · rw [notMem_support_iff.mp hb, zero_mul, mul_zero]
      exact (Φ.space _).zero_mem
  · rw [w883176, eval₂_mul, eval₂_C, w476678 p ξ w005195 (fun i => (hξ i).1), ← mul_assoc,
      map_pow, ← mul_pow, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => (hξ i).1, map_one, one_pow, one_mul]

end w403962.w506519
