module
public import Q.M32042

@[expose] public section

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w613796

theorem w698249 {R : Type*} [CommRing R] (f : R[X]) :
    f.coeff 1 = (Polynomial.derivative f).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
variable {p : ℕ} [Fact p.Prime]

private theorem w856614 {T : Type*} [CommRing T] (b : WittVector p T) (j : ℕ) :
    WittVector.ghostComponent j b =
      ∑ l ∈ Finset.range (j + 1), (p : T) ^ l * b.coeff l ^ p ^ (j - l) := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]

theorem w092235 {S : Type*} [CommRing S] (a : WittVector p S) (j : ℕ) :
    ∑ l ∈ Finset.range (j + 1), (p : S[X]) ^ l *
      ((WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])).coeff l)
        ^ p ^ (j - l)
      = Polynomial.C (WittVector.ghostComponent j a) + Polynomial.X ^ p ^ j := by
  rw [← w856614, map_add, WittVector.ghostComponent_teichmuller, w856614, w856614]
  simp [WittVector.map_coeff]

theorem w020149 {S : Type*} [CommRing S] (a : WittVector p S) (l : ℕ) :
    ((WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])).coeff l).eval
      0 = a.coeff l := by
  rw [← Polynomial.coe_evalRingHom, ← WittVector.map_coeff, map_add, WittVector.map_teichmuller]
  simp [WittVector.map_coeff]

theorem w631592 {S : Type*} [CommRing S] [IsDomain S] [CharZero S] (a : WittVector p S)
    (j : ℕ) (hj : 1 ≤ j) :
    ∑ l ∈ Finset.range (j + 1), a.coeff l ^ (p ^ (j - l) - 1) *
      ((WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])).coeff
        l).coeff 1
      = 0 := by
  have hp := (Fact.out : p.Prime)
  have h1 : p ^ j - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) hp.one_lt)
  apply mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hp.ne_zero) : (p : S) ^ j ≠ 0)
  rw [mul_zero, Finset.mul_sum]
  convert congrArg (fun g => (Polynomial.derivative g).eval 0) (w092235 a j) using 1
  · simp only [Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [Polynomial.derivative_pow, w020149, ← w698249]
    rw [← pow_mul_pow_sub (p : S) (Finset.mem_range_succ_iff.1 hl)]; ring
  · simp only [map_add, Polynomial.derivative_C, Polynomial.derivative_X_pow]; simp [zero_pow h1]
end w613796

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

theorem w884104 (a : WittVector p S) (j : ℕ) (hj : 1 ≤ j) :
    ∑ l ∈ Finset.range (j + 1), a.coeff l ^ (p ^ (j - l) - 1) *
      ((WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])).coeff
        l).coeff 1
      = 0 := by
  let φ : MvPolynomial ℕ ℤ →+* S := eval₂Hom (Int.castRingHom S) a.coeff
  let A : WittVector p (MvPolynomial ℕ ℤ) := WittVector.mk p X
  have hA : WittVector.map φ A = a := WittVector.ext fun n => by simp [φ, A, WittVector.map_coeff]
  have hy : WittVector.map (Polynomial.mapRingHom φ)
      (WittVector.map Polynomial.C A + WittVector.teichmuller p Polynomial.X) =
      WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X]) := by
    rw [map_add, WittVector.map_teichmuller, ← hA]
    congr 1
    · exact WittVector.ext fun n => by simp [WittVector.map_coeff]
    · simp
  have h := congrArg φ (w613796.w631592 A j hj)
  rw [map_zero, map_sum] at h
  rw [← hy, ← hA]
  simp only [WittVector.map_coeff, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  simpa only [map_mul, map_pow] using h
end w548559
