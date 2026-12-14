import P.M89961
import P.M82865

noncomputable section
namespace w439130.w660845
open Polynomial

namespace v743419

theorem v003874 {R S M : Type} [Semiring R] [Semiring S] [AddCommMonoid M] (φ : R →+* S) (q : R[X])
    (F : ℕ → S → M) (hF : ∀ i, F i 0 = 0) : (q.map φ).sum F = q.sum fun i c => F i (φ c) := by
  rw [Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_subset (Polynomial.support_map_subset φ q) (fun i _ hi => by rw [notMem_support_iff.mp hi, hF])]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]

theorem w994362 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a N : ℕ) (G : R[X][X]) :
    MvPolynomial.map f (w857822 a N G) = w857822 a N (G.map (mapRingHom f)) := by
  simp (disch := simp) only [w857822, v003874, Polynomial.coe_mapRingHom]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

theorem w429166 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : v088177 a N G) :
    (w857822 a N G).IsWeightedHomogeneous (w831172 a N) (2 * N * (a * N)) := by
  unfold w857822
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have w999028 : i ≤ N := hG.deg ▸ le_natDegree_of_mem_supp i hi
  have hj' : j ≤ a * (N - i) := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have hle : j + a * i ≤ a * N := by
    calc j + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right hj' _
      _ = a * N := by rw [← mul_add, Nat.sub_add_cancel w999028]
  have h := (((MvPolynomial.isWeightedHomogeneous_C (w831172 a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (w831172 a N) 0).pow j)).mul
      ((MvPolynomial.isWeightedHomogeneous_X R (w831172 a N) 1).pow i)).mul
        ((MvPolynomial.isWeightedHomogeneous_X R (w831172 a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  have w579066 : w831172 a N 0 = 2 * N := rfl
  have w247127 : w831172 a N 1 = 2 * N * a := rfl
  have w187560 : w831172 a N 2 = 1 := rfl
  rw [w579066, w247127, w187560, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show j + a * i + k - a * i - j = k by omega]
  ring

end v743419

theorem w172067 : v743419 := by
  intro p _ K _ _ a N G hG
  obtain ⟨-, C0, h0, h1, h2, h3⟩ :=
    v743419.w307472 (p := p) (K := K) (v743419.w429166 hG)
  rw [v743419.w994362] at h1 h2 h3
  exact ⟨C0, ⟨h0, h3⟩, h1, h2⟩

end w439130.w660845
