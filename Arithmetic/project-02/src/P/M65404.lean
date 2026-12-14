import P.M86068

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w270277
open w772194 (v506607 w142498)

private theorem w130063 {S ι : Type*} [CommRing S] (c z : ι → S) (e : ι → ℕ) (t : Finset ι) :
    (∏ i ∈ t, (Polynomial.C (c i) + Polynomial.C (z i) * Polynomial.X) ^ e i).natDegree ≤ ∑ i ∈ t, e i ∧
      (∏ i ∈ t, (Polynomial.C (c i) + Polynomial.C (z i) * Polynomial.X) ^ e i).coeff (∑ i ∈ t, e i) =
        ∏ i ∈ t, z i ^ e i := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih =>
    have w745081 : (Polynomial.C (c i) + Polynomial.C (z i) * Polynomial.X).natDegree ≤ 1 := by compute_degree
    have w462571 := Polynomial.natDegree_pow_le_of_le (e i) w745081
    have hcoeff := Polynomial.coeff_pow_of_natDegree_le (m := e i) w745081
    rw [mul_one] at w462571 hcoeff
    rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons]
    refine ⟨Polynomial.natDegree_mul_le_of_le w462571 ih.1, ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le w462571 ih.1, hcoeff, ih.2]
    simp

theorem w961478 {S ι : Type*} [CommRing S] [Algebra ℂ S] (c : ι → S) (z : ι → ℂ)
    (P : MvPolynomial ι ℂ) {d : ℕ} (hd : P.totalDegree ≤ d) :
    (MvPolynomial.aeval (fun i => Polynomial.C (c i) + Polynomial.C (algebraMap ℂ S (z i)) * Polynomial.X) P).natDegree
      ≤ d ∧ (MvPolynomial.aeval (fun i => Polynomial.C (c i) + Polynomial.C (algebraMap ℂ S (z i)) * Polynomial.X)
        P).coeff d = algebraMap ℂ S (MvPolynomial.eval z (MvPolynomial.homogeneousComponent d P)) := by
  have w795580 : ∀ s ∈ P.support, ∑ i ∈ s.support, s i ≤ d := fun s hs => (MvPolynomial.le_totalDegree hs).trans hd
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  simp only [Polynomial.algebraMap_apply]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => (Polynomial.natDegree_C_mul_le _ _).trans
    ((w130063 c _ s s.support).1.trans (w795580 s hs)), Finset.sum_congr rfl fun s hs => ?_⟩
  obtain ⟨h₁, h₂⟩ := w130063 c (fun i => algebraMap ℂ S (z i)) s s.support
  rw [Polynomial.coeff_C_mul, Finsupp.degree_apply]
  split_ifs with h
  · rw [← h, h₂, MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    simp only [map_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h₁.trans_lt ((w795580 s hs).lt_of_ne h)), mul_zero]

theorem w725050 {S R ι : Type*} [CommRing S] [CommRing R] [Algebra ℂ S] [Algebra ℂ R] [Algebra S R]
    [IsScalarTower ℂ S R] {c : ι → S} {z : ι → ℂ} {u : R} {P : MvPolynomial ι ℂ}
    (hz : MvPolynomial.eval z (MvPolynomial.homogeneousComponent P.totalDegree P) ≠ 0)
    (h : MvPolynomial.aeval (fun i => algebraMap S R (c i) + z i • u) P = 0) : IsIntegral S u := by
  obtain ⟨h₁, h₂⟩ := w961478 c z P le_rfl
  set q := MvPolynomial.aeval (fun i => Polynomial.C (c i) + Polynomial.C (algebraMap ℂ S (z i)) * Polynomial.X) P
    with hq
  have w432456 : Polynomial.aeval u q = 0 := by
    rw [← h, hq]
    refine (MvPolynomial.comp_aeval_apply (φ := (Polynomial.aeval u).restrictScalars ℂ) _ P).trans ?_
    congr 2 with i
    simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  refine ⟨Polynomial.C (algebraMap ℂ S (MvPolynomial.eval z (MvPolynomial.homogeneousComponent P.totalDegree P))⁻¹) * q,
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ ((Polynomial.natDegree_C_mul_le _ _).trans h₁) ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, h₂, ← map_mul, inv_mul_cancel₀ hz, map_one]
  · rw [← Polynomial.aeval_def, map_mul, w432456, mul_zero]

theorem w134384 {ι : Type*} {P : MvPolynomial ι ℂ} (hP : P ≠ 0) (i : ι) :
    ∃ z : ι → ℂ, z i ≠ 0 ∧ MvPolynomial.eval z (MvPolynomial.homogeneousComponent P.totalDegree P) ≠ 0 := by
  obtain ⟨s, hs, w361782⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.2 hP)
    fun s => s.sum fun _ e => e
  have htop : MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := fun h => by
    have h' := MvPolynomial.coeff_homogeneousComponent P.totalDegree P s
    rw [h, ite_eq_left (show s.degree = P.totalDegree from w361782.symm)] at h'
    exact MvPolynomial.mem_support_iff.1 hs h'.symm
  by_contra hcon
  refine mul_ne_zero (MvPolynomial.X_ne_zero i) htop (MvPolynomial.funext fun z => ?_)
  rw [map_mul, MvPolynomial.eval_X, map_zero, mul_eq_zero]
  by_contra hz
  exact hcon ⟨z, (not_or.1 hz).1, (not_or.1 hz).2⟩

end w439130.w705092.v776857.w270277
