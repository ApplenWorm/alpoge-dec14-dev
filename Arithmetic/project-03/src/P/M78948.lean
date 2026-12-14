module
public import P.M38663

noncomputable section

namespace w439130.w611278

open IntermediateField Polynomial Module

private lemma w273548 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {γ δ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hδ : ∀ x : K, δ x = x)
    (hγ : w864268.w432164 w γ) :
    w864268.w432164 w ((δ.trans γ).trans δ.symm) := by
  obtain ⟨p, hp, e, he, w609581⟩ := hγ
  refine ⟨p, hp, e.comp (δ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun z => ?_,
    fun z hz => ?_⟩
  · simpa [hδ] using he z
  · have h := w609581 (δ z) hz
    simpa using h

private lemma w528618 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x = x) :
    ∀ x ∈ adjoin K S, γ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hγ x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma w016833 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x ∈ adjoin K S) :
    ∀ x ∈ adjoin K S, γ x ∈ adjoin K S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x =>
    rw [show (algebraMap K (AlgebraicClosure ℚ)) x = (x : AlgebraicClosure ℚ) from rfl, hγ x]
    exact IntermediateField.algebraMap_mem _ x
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma w876011 {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    a * m.factorial ≤ (a * m).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have h1 : m.factorial ≤ (a * m).factorial := Nat.factorial_le (Nat.le_mul_of_pos_left m ha)
    have h2 : (a * m + 1).factorial ≤ ((a + 1) * m).factorial := Nat.factorial_le (by nlinarith)
    have h3 : 2 ≤ a * m + 1 := by nlinarith
    rw [Nat.factorial_succ] at h2
    nlinarith

public theorem w170414 : w832918 := by
  intro K L _ hKL
  classical
  set w692049 : IntermediateField K (AlgebraicClosure ℚ) := extendScalars hKL
  have : FiniteDimensional ℚ w692049 := inferInstanceAs (FiniteDimensional ℚ L)
  have : FiniteDimensional K w692049 := FiniteDimensional.right ℚ K w692049
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K w692049
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K w692049
  set a : AlgebraicClosure ℚ := (α : AlgebraicClosure ℚ)
  have w073567 : a ∈ L := α.2
  have hai : IsIntegral K a := (IsIntegral.of_finite K α).map (IsScalarTower.toAlgHom K w692049 _)
  set f := minpoly K a
  have hfα : minpoly K α = f := IntermediateField.minpoly_eq α
  have w029106 : f ≠ 0 := minpoly.ne_zero hai
  have hsep : f.Separable := (minpoly.irreducible hai).separable
  have hsplit : (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  set E := adjoin K (f.rootSet (AlgebraicClosure ℚ))
  have w931121 : a ∈ f.rootSet (AlgebraicClosure ℚ) := mem_rootSet.2 ⟨w029106, minpoly.aeval K a⟩
  have w386395 : w692049 = K⟮a⟯ := by
    have h := congrArg (IntermediateField.map w692049.val) hα
    rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, eq_comm] at h
  have hm : finrank K w692049 = f.natDegree := by
    rw [← finrank_top', ← hα, adjoin.finrank (IsIntegral.of_finite K α), hfα]
  have : FiniteDimensional K E :=
    finiteDimensional_adjoin fun x hx => (isAlgebraic_of_mem_rootSet hx).isIntegral
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have w744559 : finrank K E ≤ f.natDegree.factorial := by
    have : Fact (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := ⟨hsplit⟩
    have : f.IsSplittingField K E := adjoin_rootSet_isSplittingField hsplit
    rw [(IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hsep,
      ← card_rootSet_eq_natDegree hsep hsplit, ← Nat.card_eq_fintype_card, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f (AlgebraicClosure ℚ))
  refine ⟨E.restrictScalars ℚ, ?_, inferInstanceAs (FiniteDimensional ℚ E), ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ w692049 := hx
    rw [w386395] at hx'
    exact adjoin_simple_le_iff.2 (subset_adjoin _ _ w931121) hx'
  · have h1 : finrank ℚ (E.restrictScalars ℚ) = finrank ℚ K * finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    have h2 : finrank ℚ L = finrank ℚ K * finrank K w692049 := (Module.finrank_mul_finrank ℚ K w692049).symm
    have hK : 1 ≤ finrank ℚ K := Module.finrank_pos
    have w462060 : 1 ≤ finrank K w692049 := Module.finrank_pos
    rw [h1, h2]
    calc finrank ℚ K * finrank K E ≤ finrank ℚ K * (finrank K w692049).factorial := by
          rw [hm]; exact Nat.mul_le_mul_left _ w744559
      _ ≤ _ := w876011 hK w462060
  · intro σ hσ x hx
    refine w016833 σ hσ (fun r hr => subset_adjoin _ _ ?_) x hx
    let w273112 : AlgebraicClosure ℚ →ₐ[K] AlgebraicClosure ℚ :=
      { (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) with commutes' := fun x => hσ x }
    refine mem_rootSet.2 ⟨w029106, ?_⟩
    have h := Polynomial.aeval_algHom_apply w273112 r f
    rw [(mem_rootSet.1 hr).2, map_zero] at h
    exact h
  · intro w hw γ w029894 w890232 x hx
    refine w528618 γ w029894 (fun r hr => ?_) x hx
    have hr' : minpoly K r = minpoly K a :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) (mem_rootSet.1 hr).2
        (minpoly.monic hai)).symm
    have : IsAlgClosure K (AlgebraicClosure ℚ) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
    obtain ⟨δ, hδ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (AlgebraicClosure ℚ)).1 hr'
    set w116153 := δ.restrictScalars ℚ
    have w790760 : ∀ x : K, w116153 x = x := fun x => δ.commutes x
    have w887779 : ∀ x : K, ((w116153.trans γ).trans w116153.symm) x = x := by
      intro x
      simp only [AlgEquiv.trans_apply, w790760, w029894]
      exact w116153.symm_apply_eq.2 (w790760 x).symm
    have hfix := hw _ w887779 (w273548 w790760 w890232) a w073567
    simp only [AlgEquiv.trans_apply] at hfix
    have h := (w116153.symm_apply_eq.1 hfix).symm
    rw [← show w116153 a = r from hδ]
    exact h.symm
end w439130.w611278
