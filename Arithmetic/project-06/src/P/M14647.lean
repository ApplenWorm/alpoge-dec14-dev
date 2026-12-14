import P.M89961
import P.M68125

noncomputable section
namespace w439130.w660845
open Polynomial
open D (w101995 w314397)

namespace w777685
variable {K : Type} [Field K]

def w851589 (K : Type) [Field K] (N : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] w101995 K :=
  MvPolynomial.aeval ![MvPolynomial.X (0, 0), MvPolynomial.X (2, 0) ^ (2 * N)]

theorem w444776 (N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    w851589 K N (f.homogenize n) = ∑ j ∈ f.support, MvPolynomial.C (f.coeff j) * MvPolynomial.X (0, 0) ^ j *
      MvPolynomial.X (2, 0) ^ (2 * N * (n - j)) := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow, homogenize_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [homogenize_C_mul, homogenize_X_pow ((le_natDegree_of_mem_supp j hj).trans hf)]
  simp [w851589, pow_mul, mul_assoc]

theorem w987544 (a N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    hom a N (2 * N * n) (C f) = w851589 K N (f.homogenize n) := by
  rw [w444776 N hf, hom, sum_C_index (sum_zero_index _), sum_def]
  simp [Nat.mul_sub]

theorem w852684 (p a N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    (w851589 K N (f.homogenize n)).IsWeightedHomogeneous (w499190 (w831172 a N) p) (2 * N * n) := by
  rw [w444776 N hf]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ((le_natDegree_of_mem_supp j hj).trans hf)
  have h := ((MvPolynomial.isWeightedHomogeneous_C (w499190 (w831172 a N) p) (f.coeff j)).mul
    (w314397 (MvPolynomial.isWeightedHomogeneous_X K (w499190 (w831172 a N) p) (0, 0)) j)).mul
    (w314397 (MvPolynomial.isWeightedHomogeneous_X K (w499190 (w831172 a N) p) (2, 0))
      (2 * N * (j + i - j)))
  convert h using 1
  simp [w499190, w831172]
  ring

end w777685

open w777685 in
theorem w390814 : w777685 := by
  intro p K _ a N T δ n Δ hΔ hδ
  rw [w987544 a N le_rfl]
  refine ⟨w852684 p a N le_rfl, ?_⟩
  have hE : Δ ^ T ≠ 0 := pow_ne_zero _ hΔ
  have hle : T * Δ.natDegree ≤ T * δ := Nat.mul_le_mul_left _ hδ
  have hr : ((X : K[X]) ^ (T * δ + n) % Δ ^ T).natDegree ≤ T * δ :=
    (natDegree_le_natDegree (degree_mod_lt _ hE).le).trans (natDegree_pow Δ T ▸ hle)
  have hdm := EuclideanDomain.div_add_mod ((X : K[X]) ^ (T * δ + n)) (Δ ^ T)
  have hq : ((X : K[X]) ^ (T * δ + n) / Δ ^ T).natDegree ≤ T * δ + n - T * Δ.natDegree := by
    rcases eq_or_ne ((X : K[X]) ^ (T * δ + n) / Δ ^ T) 0 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · have h1 := natDegree_mul hE h
      rw [eq_sub_of_add_eq hdm, natDegree_pow] at h1
      have h2 := natDegree_sub_le_of_le (natDegree_X_pow_le (R := K) (T * δ + n)) hr
      omega
  refine ⟨_, _, ?_, w852684 p a N hq, w852684 p a N hr⟩
  have w462571 : (Δ ^ T).homogenize (T * Δ.natDegree) = Δ.homogenize Δ.natDegree ^ T := by
    simpa using homogenize_finsetProd (s := Finset.range T) (p := fun _ => Δ) (n := fun _ => Δ.natDegree)
      fun _ _ => le_rfl
  have h1 := homogenize_mul _ _ (natDegree_pow Δ T).le hq
  have h2 := homogenize_mul _ (1 : K[X]) hr (n := n) (by simp)
  rw [Nat.add_sub_of_le (hle.trans (Nat.le_add_right _ _)), w462571] at h1
  rw [mul_one, homogenize_one] at h2
  have h := congrArg (fun f : K[X] => w851589 K N (f.homogenize (T * δ + n))) hdm
  simp only [homogenize_add, h1, h2, homogenize_X_pow le_rfl, Nat.sub_self, pow_zero, mul_one, map_add, map_mul,
    map_pow] at h
  rw [show w851589 K N (MvPolynomial.X 0) = MvPolynomial.X (0, 0) by simp [w851589],
    show w851589 K N (MvPolynomial.X 1) = MvPolynomial.X (2, 0) ^ (2 * N) by simp [w851589], ← pow_mul] at h
  rw [← h, mul_comm]

end w439130.w660845
