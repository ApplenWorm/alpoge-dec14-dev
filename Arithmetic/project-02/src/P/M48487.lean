module
public import P.M64041

@[expose] public section

noncomputable section
namespace w387988.w430892.w990336
open MvPolynomial w439130.V.w618655

theorem w246227 {K ι : Type} [CommRing K] [Algebra ℚ K] (z : ι → K) (x : K)
    (P : MvPolynomial (Option ι) ℚ) :
    (optionEquivLeft ℚ ι P).eval₂ (aeval z).toRingHom x = aeval (fun o : Option ι => o.elim x z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w014352 {K σ : Type} [CommRing K] [Algebra ℚ K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x (P.map (Int.castRingHom ℚ)) = aeval x P := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem w907654 {K : Type} [Field K] [CharZero K] {r : ℕ} (y : Fin r → K)
    (hy : AlgebraicIndependent ℚ y) (u : K) (hu : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u) {b : ℕ}
    {R : MvPolynomial (Option (Fin r)) ℤ} (hR : v992012 b R) (w221876 : R ≠ 0)
    (w286941 : aeval (fun o : Option (Fin r) => o.elim u y) R = 0) :
    ∃ P : MvPolynomial (Option (Fin r)) ℤ, v992012 ((b + 2) ^ (r + 3)) P ∧
      aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
      (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
        P.map (Int.castRingHom ℚ) ∣ Q) ∧
      ∀ (L : Type) [Field L] [CharZero L] (y' : Fin r → L), ∃ s : Finset L, s.card ≤ b ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
  classical
  let A := MvPolynomial (Fin r) ℚ
  letI : Algebra A K := (aeval y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap A K) := algebraicIndependent_iff_injective_aeval.1 hy
  have hint : IsIntegral A u := by
    obtain ⟨p, hm, hp⟩ := hu
    refine ⟨p.map hy.aevalEquiv.symm.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hy.aevalEquiv.apply_symm_apply s)
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  set m := minpoly A u with w206037
  set e := optionEquivLeft ℚ (Fin r)
  have w000881 : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = Polynomial.aeval u (e Q) := fun Q => by
    rw [Polynomial.aeval_def]
    exact (w246227 y u Q).symm
  have hdvd : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 → m ∣ e Q := fun Q hQ =>
    minpoly.isIntegrallyClosed_dvd hint (p := e Q) (by rw [← w000881]; exact hQ)
  have w956047 : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 → e.symm m ∣ Q := fun Q hQ => by
    obtain ⟨S, hS⟩ := hdvd Q hQ
    exact ⟨e.symm S, by apply e.injective; simp [hS]⟩
  set R' := R.map (Int.castRingHom ℚ)
  have w954596 : aeval (fun o : Option (Fin r) => o.elim u y) R' = 0 := by rw [w014352]; exact w286941
  have w513716 : R' ≠ 0 := fun h => w221876 (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa [R'] using h))
  obtain ⟨P, c, hc, hPc, hPb⟩ := w254951 hR w221876 (w956047 R' w954596)
  rw [Fintype.card_option, Fintype.card_fin] at hPb
  have hunit : IsUnit (C c : MvPolynomial (Option (Fin r)) ℚ) := (isUnit_iff_ne_zero.mpr hc).map C
  have w780938 : ∀ x : Option (Fin r) → K, aeval x P = c • aeval x (e.symm m) := fun x => by
    rw [← w014352, hPc, map_mul, aeval_C, Algebra.smul_def]
  refine ⟨P, hPb, ?_, fun Q hQ => ?_, fun L _ _ y' => ?_⟩
  · rw [w780938, w000881, AlgEquiv.apply_symm_apply, minpoly.aeval, smul_zero]
  · rw [hPc]
    exact hunit.mul_left_dvd.mpr (w956047 Q hQ)
  ·
    let φ : A →+* L := (aeval y' : A →ₐ[ℚ] L).toRingHom
    let p : Polynomial L := (Polynomial.C (c : L)) * m.map φ
    have w295639 : (m.map φ).Monic := (minpoly.monic hint).map φ
    have hp0 : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hc)) w295639.ne_zero
    have w398643 : ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = p.eval α := fun α => by
      rw [← w014352, hPc, map_mul, aeval_C, ← w246227 y' α, AlgEquiv.apply_symm_apply]
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, eq_ratCast]
      rfl
    have w795580 : p.natDegree ≤ b := by
      rw [Polynomial.natDegree_C_mul (by exact_mod_cast hc), (minpoly.monic hint).natDegree_map φ]
      have w713276 : e R' ≠ 0 := fun h => w513716 (e.injective (by simpa using h))
      refine (Polynomial.natDegree_le_of_dvd (hdvd R' w954596) w713276).trans ?_
      rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree _ _).trans ((Finset.sup_mono (support_map_subset _ _)).trans hR.1)
    refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans w795580),
      fun α hα => ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, ← w398643]
    exact hα

end w387988.w430892.w990336
