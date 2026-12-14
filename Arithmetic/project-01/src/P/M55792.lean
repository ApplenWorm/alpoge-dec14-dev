import Mathlib

set_option autoImplicit false
namespace w341306.w553107
open Polynomial

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]

theorem w135425 {x : L} (hx : x ≠ 0) : (⊤ : ValuationSubring L).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring L).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring L).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 hx))] at h2
  exact le_antisymm h1 h2

omit [Algebra k K] in
theorem v407508 (D : Derivation k L L)
    (h : ∀ y : L, IsAlgebraic (IntermediateField.adjoin k {x | D x = 0}) y → D y = 0) (q : K[X]) (hq : q ≠ 0)
    (hc : ∀ i, D (algebraMap K L (q.coeff i)) = 0) (y : L) (hy : aeval y q = 0) : D y = 0 := by
  apply h
  obtain ⟨q', hq'⟩ : q.map (algebraMap K L) ∈ lifts (algebraMap (IntermediateField.adjoin k {x | D x = 0}) L) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, IntermediateField.subset_adjoin k _ (hc i)⟩, (coeff_map _ _).symm⟩
  rw [coe_mapRingHom] at hq'
  refine ⟨q', ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq'
    exact (Polynomial.map_ne_zero hq) hq'.symm
  · rw [aeval_def, eval₂_eq_eval_map, hq', eval_map_algebraMap]
    exact hy

theorem v179057 [IsScalarTower k K L] (D : Derivation k L L) (s : Set K) (hs : ∀ x ∈ s, D (algebraMap K L x) = 0) (x : K)
    (hx : x ∈ Algebra.adjoin k s) : D (algebraMap K L x) = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => rw [← IsScalarTower.algebraMap_apply]; exact D.map_algebraMap r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [map_mul, D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem v469795 (S : Set K) (hS : S.Finite) : ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent k τ ∧ (∀ a, τ a ∈ S) ∧
    ∀ x ∈ S, IsAlgebraic (Algebra.adjoin k (Set.range τ)) x := by
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid k K).exists_isBasis S (Set.subset_univ _)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  have : Finite s := (hS.subset h2).to_subtype
  let e := (Finite.equivFin s).symm
  have hr : Set.range (fun a => (e a : K)) = s := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact (e a).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  exact ⟨_, fun a => (e a : K), AlgebraicIndependent.comp h1 e e.injective, fun a => h2 (e a).2, by rw [hr]; exact h3⟩

theorem w629161 (D : Derivation k L L) (m : Multiset L) : (∀ a ∈ m, D a = 0) →
    ∀ i, D (((m.map fun a => X - C a).prod).coeff i) = 0 := by
  induction m using Multiset.induction_on with
  | empty =>
    intro _ i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a m ih =>
    intro h i
    have h1 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have h2 := h a (Multiset.mem_cons_self a m)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    cases i with
    | zero => rw [mul_coeff_zero, D.leibniz, h1]; simp [h2]
    | succ i => rw [coeff_mul_X_sub_C, map_sub, D.leibniz, h1, h1, h2]; simp

omit [Algebra k K] in
theorem conj [Normal K L] (D : Derivation k L L) (y : L) (h : ∀ σ : L ≃ₐ[K] L, D (σ y) = 0) (i : ℕ) :
    D (algebraMap K L ((minpoly K y).coeff i)) = 0 := by
  have hi : IsIntegral K y := Normal.isIntegral inferInstance y
  have hs := Normal.splits (F := K) inferInstance y
  rw [← coeff_map, hs.eq_prod_roots_of_monic ((minpoly.monic hi).map _)]
  refine w629161 D _ (fun a ha => ?_) i
  have h0 : aeval a (minpoly K y) = 0 := by
    rw [← eval_map_algebraMap]
    exact (isRoot_of_mem_roots ha).eq_zero
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hi.isAlgebraic h0
  rw [← hσ]
  exact h σ

theorem w265185 [IsScalarTower k K L] [Normal K L] {ι : Type}
    (w197245 : ∀ (D : Derivation k L L) (y : L), IsAlgebraic (IntermediateField.adjoin k {x | D x = 0}) y → D y = 0)
    (T : Finset ι) (G : ι → L)
    (hG : ∀ D : Derivation k L L, (∀ α ∈ T, D (G α) = 0) → ∀ α ∈ T, ∀ σ : L ≃ₐ[K] L, D (σ (G α)) = 0) :
    ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent k τ ∧
      ∀ D : Derivation k L L, (∀ a, D (algebraMap K L (τ a)) = 0) ↔ ∀ α ∈ T, D (G α) = 0 := by
  obtain ⟨p, τ, h1, h2, h3⟩ := v469795 (k := k) (⋃ α ∈ T, ((minpoly K (G α)).coeffs : Set K))
    (T.finite_toSet.biUnion fun α _ => Finset.finite_toSet _)
  refine ⟨p, τ, h1, fun D => ⟨fun h α hα => ?_, fun h a => ?_⟩⟩
  · refine v407508 D (w197245 D) (minpoly K (G α)) (minpoly.ne_zero (Normal.isIntegral inferInstance _)) (fun i => ?_) _
      (minpoly.aeval K _)
    by_cases h0 : (minpoly K (G α)).coeff i = 0
    · rw [h0, map_zero, map_zero]
    obtain ⟨q, hq, w190203⟩ := h3 ((minpoly K (G α)).coeff i)
      (Set.mem_biUnion hα (Finset.mem_coe.2 (mem_coeffs_iff.2 ⟨i, mem_support_iff.2 h0, rfl⟩)))
    refine v407508 D (w197245 D) (q.map (algebraMap _ K)) ((Polynomial.map_ne_zero_iff Subtype.val_injective).2 hq)
      (fun j => ?_) _ ?_
    · rw [coeff_map]
      exact v179057 D _ (by rintro _ ⟨a, rfl⟩; exact h a) _ (q.coeff j).2
    · rw [aeval_algebraMap_apply, aeval_map_algebraMap, w190203, map_zero]
  · obtain ⟨α, hα, ha⟩ := Set.mem_iUnion₂.1 (h2 a)
    obtain ⟨i, -, hi⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 ha)
    rw [hi]
    exact conj D _ (hG D h α hα) i

end w341306.w553107
