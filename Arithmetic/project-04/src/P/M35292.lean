import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w733584

variable {K : Type} [Field K] [CharZero K]

theorem v964026 {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  have h := map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) f s
  simp only [Derivation.coeFnAddMonoidHom_apply] at h
  rw [h, Finset.sum_apply]

theorem w840867 {R : Type} [CommRing R] {m : ℕ} (c : MvPolynomial (Fin m) R) :
    finSuccEquiv R m (rename Fin.succ c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, finSuccEquiv_X_succ, map_mul]

theorem w546601 {R : Type} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin (m + 1)) R) :
    ∃ r, P = rename Fin.succ ((finSuccEquiv R m P).coeff 0) + X 0 * r := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := finSuccEquiv R m P)
  refine ⟨(finSuccEquiv R m).symm q, ?_⟩
  apply (finSuccEquiv R m).injective
  rw [map_add, map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply, w840867]
  linear_combination hq

theorem v706051 {R : Type} [CommRing R] {m : ℕ} (c : MvPolynomial (Fin (m + 1)) R)
    (h : ¬ X 0 ∣ c) : (finSuccEquiv R m c).coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
  apply h
  refine ⟨(finSuccEquiv R m).symm q, (finSuccEquiv R m).injective ?_⟩
  rw [map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply, hq]

omit [CharZero K] in
theorem w713358 {R : Type} [CommRing R] [Algebra R K] (O : ValuationSubring K) {ι : Type}
    (z : ι → K) (hR : ∀ a : R, algebraMap R K a ∈ O) (hz : ∀ i, z i ∈ O)
    (r : MvPolynomial ι R) : aeval z r ∈ O := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hR a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit [CharZero K] in
theorem w835024 (O : ValuationSubring K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ a i, M a i ∈ O) : M.det ∈ O := by
  have e := RingHom.map_det O.subtype (Matrix.of fun a i => (⟨M a i, h a i⟩ : O))
  have e' : O.subtype.mapMatrix (Matrix.of fun a i => (⟨M a i, h a i⟩ : O)) = M := by
    ext a i; rfl
  rw [e'] at e
  rw [← e]
  exact SetLike.coe_mem _

omit [CharZero K] in
theorem w464826 {R : Type} [CommRing R] [Algebra R K] (O : ValuationSubring K) {m : ℕ}
    (π : K) (w : Fin m → K) (hR : ∀ a : R, algebraMap R K a ∈ O) (hπ : O.valuation π < 1)
    (w997113 : π ∈ O) (w322930 : ∀ i, w i ∈ O)
    (hw : ∀ c : MvPolynomial (Fin m) R, c ≠ 0 → O.valuation (aeval w c) = 1)
    (P : MvPolynomial (Fin (m + 1)) R) (hP : (finSuccEquiv R m P).coeff 0 ≠ 0) :
    O.valuation (aeval (Fin.cons π w : Fin (m + 1) → K) P) = 1 := by
  have w490566 : ∀ i, (Fin.cons π w : Fin (m + 1) → K) i ∈ O := fun i =>
    Fin.cases (motive := fun i => (Fin.cons π w : Fin (m + 1) → K) i ∈ O)
      (by simpa using w997113) (fun j => by simpa using w322930 j) i
  obtain ⟨r, hr⟩ := w546601 P
  have w831384 := w713358 O _ hR w490566 r
  have hcomp : (Fin.cons π w : Fin (m + 1) → K) ∘ Fin.succ = w :=
    funext fun i => Fin.cons_succ _ _ _
  have h1 := hw _ hP
  rw [hr, map_add, map_mul, aeval_rename, hcomp, aeval_X, Fin.cons_zero,
    Valuation.map_add_eq_of_lt_left, h1]
  rw [h1, map_mul]
  calc O.valuation π * O.valuation (aeval (Fin.cons π w : Fin (m + 1) → K) r)
      ≤ O.valuation π := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr w831384)
    _ < 1 := hπ

theorem v255836 (O : ValuationSubring K) {m : ℕ} (π : K) (w : Fin m → K)
    (hq : ∀ a : ℚ, algebraMap ℚ K a ∈ O) (w452736 : π ≠ 0) (hπ : O.valuation π < 1) (w997113 : π ∈ O)
    (w322930 : ∀ i, w i ∈ O)
    (hw : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → O.valuation (aeval w P) = 1) :
    AlgebraicIndependent ℚ (Fin.cons π w : Fin (m + 1) → K) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra w713276
  have hp : finSuccEquiv ℚ m P ≠ 0 := fun h => w713276 ((finSuccEquiv ℚ m).injective (by
    rw [h, map_zero]))
  obtain ⟨q, hpq, hq'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp 0
  simp only [map_zero, sub_zero] at hpq hq'
  have hP' : P = X 0 ^ Polynomial.rootMultiplicity 0 (finSuccEquiv ℚ m P) *
      (finSuccEquiv ℚ m).symm q := by
    apply (finSuccEquiv ℚ m).injective
    rw [map_mul, map_pow, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]
    exact hpq
  have hu := w464826 (R := ℚ) O π w hq hπ w997113 w322930 hw ((finSuccEquiv ℚ m).symm q)
    (by rw [AlgEquiv.apply_symm_apply]; exact fun h => hq' (Polynomial.X_dvd_iff.mpr h))
  rw [hP', map_mul, map_pow, aeval_X, Fin.cons_zero] at hP
  rcases mul_eq_zero.mp hP with h | h
  · exact w452736 (pow_eq_zero_iff'.mp h).1
  · rw [h, map_zero] at hu
    exact zero_ne_one hu

theorem v044035 (w874244 : w780792) (w065424 : w850248.w248227)
    (hDE : w850248.w469660) {m : ℕ} (t : Fin (m + 1) → K) (hb : IsTranscendenceBasis ℚ t)
    (D : Fin (m + 1) → Derivation ℚ K K) (O : ValuationSubring K) (π : K)
    (w157548 : w556954 (m + 1) O) (w452736 : π ≠ 0) (hπ : O.valuation π < 1) :
    ∃ u₀ : Fin (m + 1) → K, (∀ i, O.valuation (u₀ i) = 1) ∧
      ∀ u, O.valuation (π * w927390 D u) ≤ O.valuation (w927390 D u₀) ^ 1 := by
  obtain ⟨hq, -, w, w322930, hw⟩ := w157548
  have w997113 : π ∈ O := (O.valuation_le_one_iff π).mp hπ.le
  set z : Fin (m + 1) → K := Fin.cons π w with hz
  have w490566 : ∀ i, z i ∈ O := fun i =>
    Fin.cases (motive := fun i => z i ∈ O) (by simpa [hz] using w997113)
      (fun j => by simpa [hz] using w322930 j) i
  have hind : AlgebraicIndependent ℚ z := v255836 O π w hq w452736 hπ w997113 w322930 hw
  have hbasis : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite hb.lift_cardinalMk_eq_trdeg.symm.le
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ K) := Algebra.IsIntegral.of_finite ℚ _
  have w198582 : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) z :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hbasis
  obtain ⟨D', -, w637352⟩ := w065424 K ⊥ (Fin (m + 1)) z w198582
  have w512847 : ∀ a : ℤ, algebraMap ℤ K a ∈ O := fun a => by
    rw [eq_intCast]; exact intCast_mem O a
  have w395399 : ∀ c : MvPolynomial (Fin m) ℤ, c ≠ 0 → O.valuation (aeval w c) = 1 := fun c hc => by
    have h := hw (map (algebraMap ℤ ℚ) c) (fun h => hc (map_injective _
      (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero])))
    rwa [aeval_map_algebraMap] at h
  have w925849 : v464271 O z 0 := fun h =>
    ⟨⟨fun a => by have h' := hq a; rwa [eq_ratCast] at h', w490566⟩, by simpa [hz] using hπ,
      fun c _ hc => w464826 (R := ℤ) O π w w512847 hπ w997113 w322930 w395399 c (v706051 c hc)⟩
  have w463900 := w874244 K O (m + 1) z D' 0 hbasis w637352 w925849
  have hbound : ∀ u : Fin (m + 1) → K, O.valuation (π * w927390 D' u) ≤ 1 := by
    intro u
    rw [O.valuation_le_one_iff]
    have h1 : π * w927390 D' u = ((Matrix.of fun a i => D' a (u i) / u i).updateRow 0
        (π • (Matrix.of fun a i => D' a (u i) / u i) 0)).det := by
      rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]; rfl
    rw [h1]
    apply w835024
    intro a i
    by_cases ha : a = 0
    · subst ha
      simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
      have h := (w463900 (u i)).1.1
      rw [O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul] at h
      simpa [hz, mul_div_assoc] using h
    · rw [Matrix.updateRow_ne ha, Matrix.of_apply]
      exact (O.valuation_le_one_iff _).mp ((w463900 (u i)).2 a ha).1
  have w407711 : ∀ i, O.valuation (1 + z i) = 1 := by
    intro i
    refine Fin.cases (motive := fun i => O.valuation (1 + z i) = 1) ?_ (fun j => ?_) i
    · rw [hz, Fin.cons_zero, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
    · have w713276 : (X j + 1 : MvPolynomial (Fin m) ℚ) ≠ 0 := fun h => by
        simpa using congrArg (MvPolynomial.eval (0 : Fin m → ℚ)) h
      have h := hw _ w713276
      rw [map_add, aeval_X, map_one] at h
      rw [hz, Fin.cons_succ, add_comm]
      exact h
  have hvol : O.valuation (w927390 D' fun i => 1 + z i) = 1 := by
    have e : w927390 D' (fun i => 1 + z i) = ∏ i, (1 + z i)⁻¹ := by
      unfold w927390
      rw [← Matrix.det_diagonal]
      congr 1
      ext a i
      simp only [Matrix.of_apply, Matrix.diagonal_apply, map_add, Derivation.map_one_eq_zero,
        zero_add, w637352]
      split_ifs with h
      · subst h; rw [one_div]
      · rw [zero_div]
    rw [e, map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, w407711 i, inv_one]
  have hD : ∀ a, D a = ∑ b, D a (z b) • D' b := by
    intro a
    have h := hDE K ⊥ K (Fin (m + 1)) z w198582 (D a - ∑ b, D a (z b) • D' b) ?_ ?_
    · exact sub_eq_zero.mp h
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      rw [Derivation.sub_apply, Derivation.map_algebraMap, Derivation.map_algebraMap, sub_zero]
    · intro i
      rw [Derivation.sub_apply, v964026]
      simp [Derivation.smul_apply, w637352]
  have w118699 : ∀ u, w927390 D u =
      (Matrix.of fun a b => D a (z b)).det * w927390 D' u := by
    intro u
    unfold w927390
    rw [← Matrix.det_mul]
    congr 1
    ext a i
    rw [Matrix.mul_apply, Matrix.of_apply]
    conv_lhs => rw [hD a]
    rw [v964026, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.of_apply, mul_div_assoc]
  refine ⟨fun i => 1 + z i, w407711, fun u => ?_⟩
  rw [pow_one, w118699, w118699, mul_left_comm]
  simp only [map_mul] at hvol ⊢
  rw [hvol, mul_one]
  exact mul_le_of_le_one_right' (by simpa only [map_mul] using hbound u)

end w733584

theorem w733584 : w975987 := by
  intro w874244 w065424 hDE d X
  cases X with
  | mk K n y T D injective zero one top basis dual =>
  intro O π w157548 w452736 hπ
  cases n with
  | zero =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun u => ?_⟩
    simp only [w931289.Le, w927390, Matrix.det_isEmpty, mul_one, map_one, one_pow]
    exact hπ.le
  | succ m => exact w733584.v044035 w874244 w065424 hDE _ basis _ O π w157548 w452736 hπ

end w439130.w705092.w374723
