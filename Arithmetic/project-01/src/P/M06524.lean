import P.M95984
import P.M64348

open w439130.w772194 MvPolynomial

namespace w439130.w772194.w367944

variable {k K F : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  [Algebra (MvPolynomial (Fin n) k) K]

theorem w621515 (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) := by
  intro p q h
  rw [hφ, hφ] at h
  exact (algebraicIndependent_iff_injective_aeval.1 hξ) h

theorem w051492 (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (w621515 hξ hφ)

theorem w366714 (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) (w : K)
    (Q : Polynomial (MvPolynomial (Fin n) k)) : w492717 ξ w Q = Polynomial.aeval w Q := by
  have e : (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom =
      algebraMap (MvPolynomial (Fin n) k) K := RingHom.ext fun p => (hφ p).symm
  rw [w492717, e, Polynomial.aeval_def]

theorem w105824 {l : MvPolynomial (Fin n) k} (hl : l ≠ 0) (N : ℕ) :
    (l ^ N).totalDegree = N * l.totalDegree := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hl) hl, ih]
    ring

theorem w027079 (w134881 : w852888) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : w557413 k ξ J w) : IsIntegral (MvPolynomial (Fin n) k) w ∧
      ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
        J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r) := by
  have := w051492 hξ hφ
  obtain ⟨Q, w544475, hQi, w715335, hQb⟩ := (w134881 k K n J ξ w hξ).1 h
  rw [w366714 hφ] at w715335
  have hw : IsIntegral (MvPolynomial (Fin n) k) w := ⟨Q, w544475, w715335⟩
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hw w715335
  have hcu : IsUnit c := (hQi.isUnit_or_isUnit hc).resolve_left (minpoly.not_isUnit _ _)
  have hQ : minpoly (MvPolynomial (Fin n) k) w = Q :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hw) w544475
      ⟨hcu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  rw [hQ]
  exact ⟨hw, hQb⟩

theorem w589243 (w134881 : w852888) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w)
    (h : ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
      J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r)) : w557413 k ξ J w := by
  have := w051492 hξ hφ
  refine (w134881 k K n J ξ w hξ).2 ⟨minpoly _ w, minpoly.monic hw,
    (minpoly.prime_of_isIntegrallyClosed hw).irreducible, ?_, h⟩
  rw [w366714 hφ]
  exact minpoly.aeval _ w

theorem w644436 (w134881 : w852888) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w) : ∃ J, w557413 k ξ J w := by
  set q := minpoly (MvPolynomial (Fin n) k) w with hq
  refine ⟨(Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree,
    w589243 w134881 hξ hφ hw fun r => ?_⟩
  rw [← hq]
  rcases lt_or_ge r q.natDegree with hr | hr
  · calc (q.coeff r).totalDegree
        ≤ (Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree :=
          Finset.le_sup (f := fun r => (q.coeff r).totalDegree) (Finset.mem_range.2 (by omega))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  · rcases hr.eq_or_lt with hr | hr
    · rw [← hr, Polynomial.coeff_natDegree, (minpoly.monic hw).leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr]
      simp

variable [Field F] [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
  [Algebra F K] [IsScalarTower (MvPolynomial (Fin n) k) F K] [FiniteDimensional F K]

theorem w261459 (w134881 : w852888) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : w557413 k ξ J w) : ∃ p : MvPolynomial (Fin n) k, p.totalDegree ≤ J ∧
      Algebra.trace F K w = algebraMap (MvPolynomial (Fin n) k) F p := by
  obtain ⟨hw, hb⟩ := w027079 w134881 hξ hφ h
  obtain ⟨N, hN⟩ := w403850 (F := F) hw
  refine ⟨(N : MvPolynomial (Fin n) k) * -(minpoly (MvPolynomial (Fin n) k) w).nextCoeff, ?_, hN⟩
  have hnc : (minpoly (MvPolynomial (Fin n) k) w).nextCoeff.totalDegree ≤ J := by
    rw [Polynomial.nextCoeff]
    split_ifs with h0
    · simp
    · have h1 := hb ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1)
      rwa [show (minpoly (MvPolynomial (Fin n) k) w).natDegree -
        ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1) = 1 by omega, mul_one] at h1
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_natCast (C : k →+* MvPolynomial (Fin n) k) N, totalDegree_C, totalDegree_neg, zero_add]
  exact hnc

include F in
theorem w421158 (w134881 : w852888) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {l g : MvPolynomial (Fin n) k}
    (hl : Prime l) (w239942 : l.totalDegree = 1) (hlg : ¬ l ∣ g) {J i : ℕ} {u : K}
    (hw : w557413 k ξ (J + i) (algebraMap (MvPolynomial (Fin n) k) K l ^ i * u))
    (hg : IsIntegral (MvPolynomial (Fin n) k) (algebraMap (MvPolynomial (Fin n) k) K g * u)) :
    w557413 k ξ J u := by
  obtain ⟨hwi, hwb⟩ := w027079 w134881 hξ hφ hw
  obtain ⟨hu, w795580, w639332⟩ := w625460 (F := F) hl hlg hwi hg
  refine w589243 w134881 hξ hφ hu fun r => ?_
  by_cases hc : (minpoly (MvPolynomial (Fin n) k) u).coeff r = 0
  · rw [hc]
    simp
  have h1 := hwb r
  rw [← w639332 r, ← w795580, totalDegree_mul_of_isDomain hc (pow_ne_zero _ hl.ne_zero),
    w105824 hl.ne_zero, w239942, mul_one, add_mul] at h1
  linarith

end w439130.w772194.w367944
