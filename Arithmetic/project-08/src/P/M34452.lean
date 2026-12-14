module
public import P.M14627

@[expose] public section

namespace w439130.w966260.v052606
open MvPolynomial

section Lemmas

private theorem w943908.v027533 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H) {x : R}
    (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

private theorem w943908.v459462 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H) {ι : Type}
    (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w943908.w529295 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H)
    {ξ w005195 : R} (hξ : ξ * w005195 = 1) (h₁ : ξ ∈ Φ.F 1) (h₂ : w005195 ∈ Φ.F 1) {N d e : ℕ} (hle : d ≤ N + e)
    (w112245 : N ≤ d + e) : w005195 ^ N * ξ ^ d ∈ Φ.F e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : w005195 ^ N * ξ ^ (N + k) = ξ ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm w005195, hξ, one_pow, one_mul]
    rw [hk]
    exact Φ.mono (by omega) (Φ.v027533 h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : w005195 ^ (d + k) * ξ ^ d = w005195 ^ k := by
      rw [pow_add, mul_comm (w005195 ^ d), mul_assoc, ← mul_pow, mul_comm w005195, hξ, one_pow, mul_one]
    rw [hk]
    exact Φ.mono (by omega) (Φ.v027533 h₂ k)

variable (p : ℕ) [Fact p.Prime]

theorem w695647 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) = ∏ i, ξ i ^ Finsupp.weight (w125640 p i) b := by
  classical
  rw [Finsupp.prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [w125640, Ne.symm hi]) (by simp)]
  rw [w125640, if_pos rfl, ← pow_mul, mul_comm]

theorem w539741 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (w125640 p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul]
  rw [← w695647 p ξ b]
  simp only [Finsupp.prod, map_prod, map_pow]

theorem w474414 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (Q : w632181 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (w125640 p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [w539741, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, zero_mul]

theorem w626151 {R : Type} [CommRing R] {s m : ℕ} (ξ w005195 : Fin s → R) (N : ℕ) (Q : w632181 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (w883176 p ξ w005195 N Q).coeff b = (∏ i, w005195 i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (w125640 p i) b) := by
  rw [w883176, coeff_C_mul, w474414]

theorem w476678 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (ξ w005195 : Fin s → R)
    (hξ : ∀ i, ξ i * w005195 i = 1) (f : R →+* A) (x : Fin s × Fin m → A) (Q : w632181 R s m) :
    eval₂ f (fun v => x v * f (w005195 v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) = eval₂ f x Q := by
  have h : (eval₂Hom f fun v : Fin s × Fin m => x v * f (w005195 v.1) ^ p ^ ((v.2 : ℕ) + 1)).comp
      (aeval (R := R) (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v)).toRingHom =
      eval₂Hom f x := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq,
        coe_eval₂Hom, eval₂_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, coe_eval₂Hom,
        eval₂_mul, eval₂_C, eval₂_X]
      rw [map_pow, mul_left_comm, ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one]
  exact RingHom.congr_fun h Q

end Lemmas

end w439130.w966260.v052606

open MvPolynomial in
theorem w439130.w966260.v052606.w491726 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w439130.w966260.v052606.w739749 p K := by
  intro p _ K _ _ s H m l c w₀ D R _ _ Φ ξ w005195 Q hξ hQ hD
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [mem_support_iff, w439130.w966260.v052606.w626151] at hb
    have hb' : Q.coeff b ≠ 0 := fun h => hb (by rw [h, zero_mul, mul_zero])
    exact (hQ b (mem_support_iff.mpr hb')).2.1
  · intro b
    rw [w439130.w966260.v052606.w626151]
    by_cases hb : b ∈ Q.support
    · obtain ⟨hd, -, -⟩ := hQ b hb
      have key : (∏ i, w005195 i) ^ (l * p ^ m) * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (w439130.w966260.v052606.w125640 p i) b) =
          Q.coeff b * ∏ i, (w005195 i ^ (l * p ^ m) * ξ i ^ Finsupp.weight (w439130.w966260.v052606.w125640 p i) b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
        ring
      rw [key]
      refine Φ.mono ?_ (Φ.mul (hD b) (Φ.v459462 Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      · simp [Finset.sum_const, mul_assoc]
      · have hi := abs_le.mp (hd i)
        refine Φ.w529295 (hξ i).1 (hξ i).2.1 (hξ i).2.2 ?_ ?_
        · zify
          linarith [hi.1, hi.2]
        · zify
          linarith [hi.1, hi.2]
    · have h0 : Q.coeff b = 0 := by simpa using hb
      rw [h0, zero_mul, mul_zero]
      exact (Φ.F _).zero_mem
  · intro A _ f x
    rw [w439130.w966260.v052606.w883176, eval₂_mul, eval₂_C,
      w439130.w966260.v052606.w476678 p ξ w005195 (fun i => (hξ i).1), ← mul_assoc, map_pow f (∏ i, w005195 i), ← mul_pow, ← map_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => (hξ i).1), map_one, one_pow, one_mul]
