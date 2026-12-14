import P.M54746
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

noncomputable section
namespace w439130.w845435
open NumberField Polynomial IntermediateField Module D

section Helpers

variable {S : Type*} [CommRing S]

private lemma w413975 (G : MvPolynomial (Fin 2) S) (j k : ℕ) :
    ((w691968 G).coeff j).coeff k = G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  refine MvPolynomial.induction_on' G (fun s c => ?_) (fun p q hp hq => ?_)
  · have hs : w691968 (MvPolynomial.monomial s c) = C (C c * X ^ s 0) * X ^ s 1 := by
      simp [w691968, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
    have key : s = Finsupp.single 0 k + Finsupp.single 1 j ↔ j = s 1 ∧ k = s 0 := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h1, h0⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [hs, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : j = s 1 ∧ k = s 0
    · rw [ite_eq_left h.1, coeff_C_mul_X_pow, ite_eq_left h.2, ite_eq_left (key.mpr h)]
    · rw [ite_eq_right (mt key.mp h)]
      by_cases h1 : j = s 1
      · rw [ite_eq_left h1, coeff_C_mul_X_pow, ite_eq_right (fun h0 => h ⟨h1, h0⟩)]
      · rw [ite_eq_right h1, coeff_zero]
  · rw [show w691968 (p + q) = w691968 p + w691968 q from MvPolynomial.eval₂_add _ _, coeff_add, coeff_add, hp, hq]
    simp

private lemma w412567 (G : MvPolynomial (Fin 2) S) {j k : ℕ}
    (h : ((w691968 G).coeff j).coeff k ≠ 0) : k + j ≤ G.totalDegree := by
  rw [w413975] at h
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  simpa [Finsupp.sum_add_index', Finsupp.sum_single_index] using this

private lemma w508856 (G : MvPolynomial (Fin 2) S) (j : ℕ) :
    ((w691968 G).coeff j).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra h
  have := w412567 G h
  omega

private lemma w593219 (G : MvPolynomial (Fin 2) S) :
    (w691968 G).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext k
  by_contra h
  have := w412567 G h
  omega

private lemma w397228 {T : Type*} [CommRing T] (f : S →+* T) (G : MvPolynomial (Fin 2) S) :
    w691968 (MvPolynomial.map f G) = (w691968 G).map (mapRingHom f) := by
  ext j k
  simp [w413975, Polynomial.coeff_map, MvPolynomial.coeff_map]

private def w459703 : MvPolynomial (Fin 2) S ≃+* S[X][X] :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom ((C : S[X] →+* S[X][X]).comp (C : S →+* S[X])) ![C X, X])
    (eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1))
    (by
      refine ringHom_ext' (ringHom_ext' ?_ ?_) ?_
      · ext r
        simp
      · simp
      · simp)
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · fin_cases i <;> simp)

private lemma w250281 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n S[X]) (d : ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d) : A.det.natDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, d := Finset.sum_le_sum (fun i _ => h _ _)
    _ = Fintype.card n * d := by simp

private lemma w921179 (f g : S[X][X]) (m n d : ℕ) (hf : ∀ k, (f.coeff k).natDegree ≤ d)
    (hg : ∀ k, (g.coeff k).natDegree ≤ d) : (resultant f g m n).natDegree ≤ (m + n) * d := by
  rw [resultant]
  refine (w250281 _ d (fun i j => ?_)).trans (by simp)
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split_ifs <;> simp [hf, hg]

end Helpers

variable {K : Type} [Field K] [NumberField K]

theorem w100985 (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (i : K →+* w340002) (δ : ℕ) (hδ : G₀.totalDegree ≤ δ)
    (hirr : Irreducible (MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) G₀)) (hy : 0 < (w691968 G₀).natDegree) :
    ∃ e : ℕ, e ≤ 2 * δ ^ 2 + δ ∧ (w691968 G₀).leadingCoeff.eval (e : 𝓞 K) ≠ 0 ∧
      (((w691968 G₀).map (evalRingHom (e : 𝓞 K))).map (algebraMap (𝓞 K) K)).Separable := by
  classical
  set A := w691968 G₀ with hA
  set φ : 𝓞 K →+* w340002 := i.comp (algebraMap (𝓞 K) K) with w121837
  have hφ : Function.Injective φ := i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have w099521 : Function.Injective (mapRingHom φ) := map_injective φ hφ
  obtain ⟨B, hB⟩ : ∃ B : w340002[X][X], B = A.map (mapRingHom φ) := ⟨_, rfl⟩
  have w327331 : B.natDegree = A.natDegree := by rw [hB]; exact natDegree_map_eq_of_injective w099521 A
  have w280292 : Irreducible B := by
    have := (MulEquiv.irreducible_iff (w459703 (S := w340002))).mpr hirr
    rwa [show w459703 (MvPolynomial.map φ G₀) = B from hB ▸ w397228 φ G₀] at this
  have hprim : B.IsPrimitive := w280292.isPrimitive (by omega)
  have w513618 : (B.map (algebraMap w340002[X] (FractionRing w340002[X]))).Separable :=
    ((hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing w340002[X])).mp w280292).separable
  have hψ : Function.Injective (algebraMap w340002[X] (FractionRing w340002[X])) := IsFractionRing.injective _ _
  have w354899 : resultant B (derivative B) ≠ 0 := by
    intro h0
    have h1 : resultant (B.map (algebraMap w340002[X] (FractionRing w340002[X])))
        (derivative (B.map (algebraMap w340002[X] (FractionRing w340002[X])))) =
        algebraMap w340002[X] (FractionRing w340002[X]) (resultant B (derivative B)) := by
      rw [derivative_map, natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ,
        resultant_map_map]
    exact resultant_ne_zero _ _ w513618 (by rw [h1, h0, map_zero])
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant B (derivative B) le_rfl le_rfl
    (Or.inl (by omega))
  have w963556 : ∀ k, (A.coeff k).natDegree ≤ δ := fun k => (w508856 G₀ k).trans hδ
  have w168020 : A.natDegree ≤ δ := (w593219 G₀).trans hδ
  have w226742 : ∀ k, (B.coeff k).natDegree ≤ δ := fun k => by
    rw [hB, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (w963556 k)
  have w183511 : ∀ k, ((derivative B).coeff k).natDegree ≤ δ := fun k => by
    rw [coeff_derivative]
    have : ((k : w340002[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ, natDegree_natCast]
    exact natDegree_mul_le.trans (by rw [this, add_zero]; exact w226742 (k + 1))
  have w041848 : (resultant B (derivative B)).natDegree ≤ (A.natDegree + (A.natDegree - 1)) * δ := by
    refine (w921179 B (derivative B) _ _ δ w226742 w183511).trans ?_
    have := natDegree_derivative_le B
    exact Nat.mul_le_mul_right _ (by omega)
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have w350418 : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have w805801 : B.leadingCoeff.natDegree ≤ δ := w226742 _
  have w599295 : B.leadingCoeff = A.leadingCoeff.map φ := by
    rw [hB, leadingCoeff_map_of_injective w099521, coe_mapRingHom]
  have w533442 : B.leadingCoeff * resultant B (derivative B) ≠ 0 := mul_ne_zero w350418 w354899
  have w627247 : (B.leadingCoeff * resultant B (derivative B)).natDegree ≤ 2 * δ ^ 2 := by
    refine natDegree_mul_le.trans ?_
    have h2 : (A.natDegree + (A.natDegree - 1)) * δ + δ = 2 * A.natDegree * δ := by
      have : A.natDegree + (A.natDegree - 1) + 1 = 2 * A.natDegree := by omega
      rw [← this]
      ring
    have h3 : 2 * A.natDegree * δ ≤ 2 * δ ^ 2 := by
      rw [sq, mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right δ w168020)
    linarith
  obtain ⟨e, he, w000881⟩ : ∃ e ∈ Finset.range (2 * δ ^ 2 + δ + 1),
      (B.leadingCoeff * resultant B (derivative B)).eval (e : w340002) ≠ 0 := by
    by_contra! h
    have hsub : (Finset.range (2 * δ ^ 2 + δ + 1)).image (Nat.cast : ℕ → w340002) ⊆
        (B.leadingCoeff * resultant B (derivative B)).roots.toFinset := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots w533442]
      exact h e he
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1
    have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (B.leadingCoeff * resultant B (derivative B)))
    linarith
  rw [eval_mul, mul_ne_zero_iff] at w000881
  obtain ⟨w971368, w828798⟩ := w000881
  refine ⟨e, Nat.lt_succ_iff.mp (Finset.mem_range.mp he), fun h0 => w971368 ?_, ?_⟩
  · rw [w599295, eval_map, ← map_natCast φ e, eval₂_at_apply, h0, map_zero]
  ·
    rw [← separable_map i, Polynomial.map_map, Polynomial.map_map]
    have hcomp : (i.comp (algebraMap (𝓞 K) K)).comp (evalRingHom (e : 𝓞 K)) =
        (evalRingHom (e : w340002)).comp (mapRingHom φ) := by
      refine RingHom.ext fun q => ?_
      simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom]
      rw [eval_map, ← map_natCast φ e, eval₂_at_apply]
      rfl
    rw [hcomp, ← Polynomial.map_map, ← hB]
    have w428092 := congrArg (Polynomial.map (evalRingHom (e : w340002))) hPQ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom] at w428092
    rw [← derivative_map] at w428092
    refine ⟨C ((resultant B (derivative B)).eval (e : w340002))⁻¹ * P.map (evalRingHom (e : w340002)),
      C ((resultant B (derivative B)).eval (e : w340002))⁻¹ * Q.map (evalRingHom (e : w340002)), ?_⟩
    have hc : C ((resultant B (derivative B)).eval (e : w340002))⁻¹ * C ((resultant B (derivative B)).eval (e : w340002)) =
        (1 : w340002[X]) := by
      rw [← C_mul, inv_mul_cancel₀ w828798, C_1]
    linear_combination C ((resultant B (derivative B)).eval (e : w340002))⁻¹ * w428092 + hc

end w439130.w845435
