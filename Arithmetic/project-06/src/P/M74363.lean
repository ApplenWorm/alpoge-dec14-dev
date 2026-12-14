import P.M37040
import P.M83573
import P.M94622
import P.M85779

noncomputable section
namespace w439130.w660845
open NumberField Polynomial

theorem v088177.w145462 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : v088177 a N G) : G.coeff N = 1 := by
  have h := hG.monic.leadingCoeff
  rwa [leadingCoeff, hG.deg] at h

namespace w768123
variable {R : Type} [CommRing R]

def v489398 (d : ℕ) (c : R[X]) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

def w475112 (a N : ℕ) (H : R[X][X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (v489398 (a * (N - i)) (H.coeff i))

theorem w262318 (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    (w475112 a N H).coeff i = if i ≤ N then v489398 (a * (N - i)) (H.coeff i) else 0 := by
  simp only [w475112, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem w438584 (d : ℕ) (c : R[X]) : (v489398 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [D.w968314]; simp at hj ⊢; omega

theorem w095694 (d : ℕ) (c : R[X]) (m : Fin 2 →₀ ℕ) :
    (v489398 d c).coeff m = 0 ∨ (v489398 d c).coeff m = c.coeff (m 1) := by
  have h : (v489398 d c).coeff m = ∑ j ∈ Finset.range (d + 1),
      if j = m 1 then (if Finsupp.single 0 (d - j) + Finsupp.single 1 j = m then c.coeff j else 0) else 0 := by
    simp only [v489398, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right]
      intro he
      apply hj
      rw [← he]
      simp
  rw [h, Finset.sum_ite_eq']
  split_ifs <;> simp

theorem w893882 (m : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem w077712 {d : ℕ} {c : R[X]} (hc : c.natDegree ≤ d) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (v489398 d c) = c := by
  have e : MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (v489398 d c) =
      ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [v489398, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w893882]
    simp
  rw [e]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem w345788 (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    ((w475112 a N H).coeff i).IsHomogeneous (a * (N - i)) := by
  rw [w262318]
  split_ifs
  · exact w438584 _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w135676 (a N : ℕ) (H : R[X][X]) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    ((w475112 a N H).coeff i).coeff m = 0 ∨ ((w475112 a N H).coeff i).coeff m = (H.coeff i).coeff (m 1) := by
  rw [w262318]
  split_ifs
  · exact w095694 _ _ _
  · exact Or.inl (by simp)

theorem w520684 (a N : ℕ) (H : R[X][X]) : (w475112 a N H).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [w262318, ite_eq_right (by omega)]

theorem w945620 {a N : ℕ} {H : R[X][X]} (hN : H.natDegree ≤ N)
    (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) : D.w710569 (w475112 a N H) = H := by
  refine Polynomial.ext fun i => ?_
  rw [D.w710569, Polynomial.coeff_map, w262318]
  split_ifs with hi
  · exact w077712 (hc i)
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem w127447 {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (c : R[X]) :
    MvPolynomial.map f (v489398 d c) = v489398 d (c.map f) := by
  simp [v489398, map_sum, MvPolynomial.map_monomial, Polynomial.coeff_map]

theorem w719305 {S : Type} [CommRing S] (f : R →+* S) (a N : ℕ) (H : R[X][X]) :
    (w475112 a N H).map (MvPolynomial.map f) = w475112 a N (H.map (mapRingHom f)) := by
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_map, w262318, w262318, Polynomial.coeff_map, coe_mapRingHom]
  split_ifs
  · exact w127447 f _ _
  · exact map_zero _

theorem w277704 [Nontrivial R] {a N : ℕ} {G : R[X][X]} (hG : v088177 a N G) : D.w977590 a N (w475112 a N G) := by
  have h1 : (w475112 a N G).coeff N = 1 := by
    rw [w262318, ite_eq_left le_rfl, hG.w145462, Nat.sub_self, Nat.mul_zero]
    simp [v489398]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one N (w520684 a N G) h1,
    natDegree_eq_of_le_of_coeff_ne_zero (w520684 a N G) (by rw [h1]; exact one_ne_zero),
    fun i _ => w345788 a N G i⟩

theorem w727814 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (j : ℕ) :
    (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] P).coeff j =
      P.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, finsetSum_coeff]
  simp only [w893882, coeff_C_mul_X_pow]
  have h1 : (Finsupp.single 0 (n - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by simp
  rw [Finset.sum_eq_single (Finsupp.single 0 (n - j) + Finsupp.single 1 j)]
  · rw [h1, ite_eq_left rfl]
  · intro m hm w713276
    rw [ite_eq_right]
    intro hj
    apply w713276
    have hsum := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [w439130.D.w702048] at hsum
    ext k
    fin_cases k <;> simp <;> omega
  · intro hm
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

end w768123

theorem v088177.map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : v088177 a N G) : v088177 a N (G.map (mapRingHom f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  wt i := by rw [Polynomial.coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)

theorem w488775.v479103 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : w488775 K Λ) : 0 ≤ Λ := by
  have h := hK 0 0
  unfold v896959.w168457 at h
  exact (Real.log_nonneg (le_max_left _ _)).trans h

theorem w488775.w475112 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : w488775 K Λ) (a N : ℕ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((w768123.w475112 a N K).coeff i).coeff m : NumberField.RingOfIntegers F) : F))) ≤ Λ := by
  rcases w768123.w135676 a N K i m with h | h
  · rw [h, w439130.D.w782200]
    simpa using hK.v479103
  · rw [h]
    exact hK i (m 1)

end w439130.w660845

