import P.M02694

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w476154.G
open Polynomial IsLocalRing
variable {R L : Type} [CommRing R] [IsDomain R] [Field L] [Algebra R L] [FaithfulSMul R L]

theorem w465068 [IsIntegrallyClosed R] [DecompositionMonoid R] {a c : R} (a0 : a ≠ 0) (c0 : c ≠ 0) (h : IsRelPrime a c) {y : L}
    (ha : IsIntegral R (a • y)) (hc : IsIntegral R (c • y)) : IsIntegral R y := by
  have e := (IsIntegrallyClosed.minpoly_smul c0 ha).symm.trans
    ((congrArg _ (smul_comm c a y)).trans (IsIntegrallyClosed.minpoly_smul a0 hc))
  have n := congrArg natDegree e
  rw [natDegree_scaleRoots, natDegree_scaleRoots] at n
  choose u hu using fun i => (h.pow (m := (minpoly R (a • y)).natDegree - i)).dvd_of_dvd_mul_right (Dvd.intro_left _
    ((coeff_scaleRoots _ c i).symm.trans ((congrArg (coeff · i) e).trans (n.symm ▸ coeff_scaleRoots (minpoly R (c • y)) a i :))).symm)
  have z := minpoly.aeval R (a • y)
  rw [aeval_eq_sum_range, Finset.sum_range_succ_comm, (minpoly.monic ha).coeff_natDegree, one_smul, Finset.sum_range] at z
  simp only [hu] at z
  generalize (minpoly R (a • y)).natDegree = n at z
  refine ⟨_, monic_X_pow_add (degree_sum_fin_lt fun i : Fin n => u i), (smul_eq_zero_iff_right (pow_ne_zero n a0)).1 (.trans ?_ z)⟩
  rw [← aeval_def, map_add, map_sum, aeval_X_pow, smul_add, Finset.smul_sum, _root_.smul_pow]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def, _root_.smul_pow, smul_smul,
    smul_smul, mul_right_comm, ← pow_add, Nat.sub_add_cancel i.2.le])
theorem w375328 [IsLocalRing R] {S : Subalgebra R L} (fg : S.toSubmodule.FG) : ∃ (n : ℕ) (x : Fin (n + 1) → L), x 0 = 1 ∧
    Submodule.span R (Set.range x) = S.toSubmodule ∧
      ∀ u : Fin (n + 1) → R, ∑ i, u i • x i ∈ maximalIdeal R • S.toSubmodule → ∀ j, u j ∈ maximalIdeal R := by
  have w920518 := fun N => Submodule.le_of_le_smul_of_le_jacobson_bot (N := N) fg (maximalIdeal_le_jacobson _)
  obtain ⟨n, ⟨x, x0, x1⟩, w544947⟩ := wellFounded_lt.has_min {n | ∃ x : Fin (n + 1) → L, x 0 = 1 ∧
      Submodule.span R (Set.range x) = S.toSubmodule} (by
    obtain ⟨n, x, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
    exact ⟨n, Fin.cons 1 x, rfl, by rw [Fin.range_cons, Submodule.span_insert_eq_span (e.ge S.one_mem), e]⟩)
  refine ⟨n, x, x0, x1, fun u h => ?_⟩
  have k : ∀ j, u j ∉ maximalIdeal R → ∀ N : Submodule R L, (∀ i, u (j.succAbove i) • x (j.succAbove i) ∈ N) →
      maximalIdeal R • S.toSubmodule ≤ N → x j ∈ N := fun j n N a b => by
    rw [Fin.sum_univ_succAbove _ j] at h
    exact (N.smul_mem_iff_of_isUnit (not_not.1 n)).1 ((N.add_mem_iff_left (N.sum_mem fun i _ => a i)).1 (b h))
  have s : ∀ j : Fin n, u j.succ ∈ maximalIdeal R := fun j => by_contra fun m => by
    obtain _ | n := n
    · exact j.elim0
    refine w544947 n ⟨x ∘ j.succ.succAbove, x0, le_antisymm ((Submodule.span_mono (Set.range_comp_subset_range _ _)).trans x1.le)
      (w920518 _ (x1.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 ((Fin.forall_iff_succAbove j.succ).2
        ⟨k _ m _ (fun i => Submodule.smul_mem _ _ ?_) le_sup_right, fun i => ?_⟩)))))⟩ n.lt_succ_self
    all_goals exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  refine Fin.cases (by_contra fun m => one_ne_zero (w920518 ⊥ (fun y t => Submodule.mem_sup_right ?_) S.one_mem : (1 : L) = 0)) s
  rw [← mul_one y, ← x0]
  exact Submodule.smul_induction_on (p := fun w => y * w ∈ maximalIdeal R • S.toSubmodule) (k 0 m _ (fun i => Submodule.smul_mem_smul
    (s i) (x1.le (Submodule.subset_span ⟨_, rfl⟩))) le_rfl) (fun r a w b => mul_smul_comm r y w ▸ Submodule.smul_mem_smul a
      (S.mul_mem t b)) fun _ _ a b => (mul_add y _ _).symm ▸ add_mem a b
theorem v764731 {O ι : Type} [CommRing O] [PreValuationRing O] (s : Finset ι) (h : s.Nonempty) (c : ι → O) : ∃ j, ∀ i ∈ s, c j ∣ c i := by
  induction h using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp⟩
  | cons a s _ _ ih => exact ih.elim fun j h => (ValuationRing.dvd_total (c a) (c j)).elim (fun d => ⟨a, (Finset.forall_mem_cons
      _ _).2 ⟨dvd_rfl, fun i m => d.trans (h i m)⟩⟩) fun d => ⟨j, (Finset.forall_mem_cons _ _).2 ⟨d, h⟩⟩

open PowerSeries in
theorem v456095 : w021657 := fun O _ _ _ e b inj alg => ⟨inferInstance, by
  let _ := e.toAlgebra
  let _ := e.rangeRestrict.toAlgebra
  have : IsScalarTower O⟦X⟧ e.range ℂ := .of_algebraMap_eq fun _ => rfl
  have sj : Function.Surjective (algebraMap O⟦X⟧ e.range) := e.rangeRestrict_surjective
  have := (faithfulSMul_iff_algebraMap_injective O⟦X⟧ ℂ).2 inj
  have := Algebra.isIntegral_of_surjective sj
  let _ := FractionRing.liftAlgebra O⟦X⟧ ℂ
  have := (algebraMap (FractionRing O⟦X⟧) ℂ).charZero
  let L := IntermediateField.adjoin (FractionRing O⟦X⟧) (b : Set ℂ)
  have : FiniteDimensional _ L := IntermediateField.finiteDimensional_adjoin fun x m =>
    ((IsFractionRing.isAlgebraic_iff O⟦X⟧ _ ℂ).1 ((alg x m).restrictScalars_of_isIntegral _)).isIntegral
  have w379032 := IsIntegralClosure.finite O⟦X⟧ (FractionRing O⟦X⟧) L (integralClosure O⟦X⟧ L)
  have : IsScalarTower O⟦X⟧ L ℂ := ⟨fun a y z => smul_mul_assoc a y.1 z⟩
  obtain ⟨S, fg, hS⟩ : ∃ S : Subalgebra O⟦X⟧ ℂ, S.toSubmodule.FG ∧ ∀ y, y ∈ S ↔ y ∈ L ∧ IsIntegral O⟦X⟧ y :=
    ⟨(integralClosure O⟦X⟧ L).map (IsScalarTower.toAlgHom _ L ℂ), ((Module.Finite.iff_fg (N := (integralClosure O⟦X⟧ L).toSubmodule)).1
      w379032).map (IsScalarTower.toAlgHom O⟦X⟧ L ℂ).toLinearMap, fun y => ⟨fun ⟨x, a, c⟩ => c ▸ ⟨x.2, IsIntegral.algebraMap a⟩, fun h => ⟨⟨y, h.1⟩, isIntegral_algebraMap_iff.1 h.2, rfl⟩⟩⟩
  obtain ⟨n, x, x0, x1, w838305⟩ := w375328 fg
  have w790841 : ∀ u : Fin (n + 1) → O⟦X⟧, ∑ i, u i • x i ∈ S := fun u =>
    x1.le ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨u, rfl⟩)
  have w106960 : (PowerSeries.X : O⟦X⟧) ≠ 0 := PowerSeries.X_ne_zero
  have w214124 := (map_ne_zero_iff _ inj).2 w106960
  have st : ∀ r : Fin (n + 1) → O⟦X⟧, ∑ i, r i • x i = 0 → ∀ i, PowerSeries.X ∣ r i := fun r z => by
    obtain ⟨j, hj⟩ := v764731 Finset.univ Finset.univ_nonempty fun i => constantCoeff (r i)
    choose u hu using fun i => hj i (Finset.mem_univ i)
    refine fun i => PowerSeries.X_dvd_iff.2 (by_contra fun n => ?_)
    replace n := left_ne_zero_of_mul ((hu i).symm.trans_ne n)
    choose w hw using fun i => PowerSeries.X_dvd_iff.2 (show constantCoeff (PowerSeries.C (constantCoeff (r j)) *
      PowerSeries.C (u i) - r i) = 0 by rw [← map_mul, ← hu, map_sub, constantCoeff_C, sub_self])
    obtain ⟨y, hy⟩ : ∃ y, (PowerSeries.X : O⟦X⟧) • y = ∑ i, PowerSeries.C (u i) • x i := ⟨_, mul_div_cancel₀ _ w214124⟩
    have a : PowerSeries.C (constantCoeff (r j)) • y = ∑ i, w i • x i := smul_right_injective ℂ w106960 (by
      beta_reduce
      rw [smul_comm, hy]
      simp only [Finset.smul_sum, smul_smul, ← hw, sub_smul, Finset.sum_sub_distrib, z, sub_zero])
    have d := mt PowerSeries.X_dvd_iff.1 ((constantCoeff_C _).trans_ne n)
    have := w838305 _ (hy ▸ Submodule.smul_mem_smul PowerSeries.X_prime.not_isUnit ((hS y).2 ⟨(eq_div_iff w214124).2 ((mul_comm _ _).trans hy) ▸
      div_mem ((hS _).1 (w790841 _)).1 ((hS _).1 (S.algebraMap_mem _)).1, w465068 w106960 (fun z => d ((dvd_zero _).trans (dvd_of_eq z.symm)))
        (PowerSeries.X_prime.irreducible.isRelPrime_iff_not_dvd.2 d) (hy ▸ ((hS _).1 (w790841 _)).2) (a ▸ ((hS _).1 (w790841 _)).2)⟩)) j
    rw [(left_eq_mul₀ n).1 (hu j), map_one] at this
    exact this isUnit_one
  have li : ∀ k (r : Fin (n + 1) → O⟦X⟧), ∑ i, r i • x i = 0 → ∀ i, PowerSeries.coeff k (r i) = 0 := fun k => by
    induction k with
    | zero => exact fun r z i => (coeff_zero_eq_constantCoeff_apply _).trans (PowerSeries.X_dvd_iff.1 (st r z i))
    | succ k ih =>
      intro r z i
      choose w hw using st r z
      simp only [hw, mul_smul, ← Finset.smul_sum] at z
      rw [hw, coeff_succ_X_mul, ih w ((smul_eq_zero_iff_right w106960).1 z)]
  refine ⟨n, x, x0, Fintype.linearIndependent_iff.2 fun g z i => ?_, fun y => ?_⟩
  · choose r hr using fun i => sj (g i)
    simp only [← hr, algebraMap_smul] at z
    rw [← hr, show r i = 0 from PowerSeries.ext fun k => li k r z i, map_zero]
  rw [← Submodule.restrictScalars_mem O⟦X⟧, Submodule.restrictScalars_span _ _ sj, x1]
  refine (hS y).trans (and_congr ⟨fun h => Subfield.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun k => ?_)
    (Set.subset_union_right.trans Subfield.subset_closure)) h, fun h => Subfield.closure_mono (Set.union_subset_union_left _ ?_) h⟩
    ⟨.tower_top, isIntegral_trans y⟩)
  · obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := O⟦X⟧) k
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (Subfield.subset_closure (.inl ⟨a, rfl⟩)) (Subfield.subset_closure (.inl ⟨c, rfl⟩))
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (IsScalarTower.algebraMap_apply O⟦X⟧ _ ℂ a).symm⟩⟩

end w581521.w476154.G
