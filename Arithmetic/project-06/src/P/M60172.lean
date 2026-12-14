module
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.v651840
open Polynomial IntermediateField

theorem w112430 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) :
    w352120 O strict D 0 := by
  constructor
  · simp
  · intro _ h
    simp at h

theorem w492208 {M : Type} [Field M] (x : M) (R : Multiset M) :
    (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval x = (R.map fun y => x - y).prod := by
  simp [derivative_mul, eval_multiset_prod, Multiset.map_map]

theorem w797133 (simple : w157996) (w560302 : w691154) {M : Type} [Field M] [CharZero M]
    (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) (x : M) (R : Multiset M) (hx : x ≠ 0)
    (hR : x ∉ R) (w573381 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y))
    (hc : ∀ i j, w352120 O strict D (((X - C x) * (R.map fun y => X - C y).prod).coeff i /
      ((X - C x) * (R.map fun y => X - C y).prod).coeff j)) : w352120 O strict D x := by
  have w713276 : (R.map fun y => x - y).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 h
    refine hR ?_
    rw [sub_eq_zero.1 hxy]
    exact hy
  refine simple M O strict D _ x (by simp) ?_ (fun j => ?_) hc
  · rw [w492208]
    exact mul_ne_zero hx w713276
  · rw [w492208]
    exact w560302 M O x R w573381 j

theorem w971993 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (x a : M) (hx : x ≠ 0) (hlt : O.valuation (x - a) < O.valuation x) (hxa : w352120 O strict D (x - a))
    (ha : w352120 O strict D a) : w352120 O strict D x := by
  have hva : O.valuation a = O.valuation x := by
    simpa using O.valuation.map_sub_eq_of_lt_left hlt
  by_cases h0 : x - a = 0
  · rwa [sub_eq_zero.1 h0]
  have hvx : O.valuation x ≠ 0 := O.valuation.ne_zero_iff.2 hx
  have ha0 : a ≠ 0 := fun h => hvx (by rw [← hva, h, map_zero])
  have e : D x / x = D (x - a) / (x - a) * ((x - a) / x) + D a / a * (a / x) := by
    rw [map_sub]
    field_simp
    ring
  have h1 : O.valuation (D (x - a) / (x - a) * ((x - a) / x)) < 1 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul_left hxa.1 _) ?_
    rw [one_mul, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvx)]
    exact hlt
  have h2 : O.valuation (D a / a * (a / x)) = O.valuation (D a / a) := by
    rw [map_mul, map_div₀ _ a x, hva, div_self hvx, mul_one]
  refine ⟨?_, fun hs h => ?_⟩
  · rw [e]
    exact O.valuation.map_add_le h1.le (h2.trans_le ha.1)
  · rw [e]
    exact O.valuation.map_add_lt h1 (h2.trans_lt (ha.2 hs (hva.trans h)))

theorem w503132 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (P : M[X]) (i j : ℕ) (h : i ∈ P.support → j ∈ P.support → w352120 O strict D (P.coeff i / P.coeff j)) :
    w352120 O strict D (P.coeff i / P.coeff j) := by
  by_cases hi : P.coeff i = 0
  · rw [hi, zero_div]
    exact w112430 O strict D
  by_cases hj : P.coeff j = 0
  · rw [hj, div_zero]
    exact w112430 O strict D
  exact h (mem_support_iff.2 hi) (mem_support_iff.2 hj)

theorem w067854 {M : Type} [Field M] (x a : M) (R : Multiset M) :
    ((X - C x) * (R.map fun y => X - C y).prod).comp (X + C a) =
      (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
  have h : ∀ b : M, (X - C b).comp (X + C a) = X - C (b - a) := fun b => by
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  rw [mul_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h]

theorem w873343 : w864623 := by
  intro simple w560302 w305471 M _ _ _ O hO K₀ x hx
  classical
  suffices H : ∀ N : ℕ, ∀ x : M, IsIntegral K₀ x → (minpoly K₀ x).natDegree = N →
      ∃ w457383 : Finset M, (∀ g ∈ w457383, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ w457383, w352120 O strict D g) →
        w352120 O strict D x from H _ x hx.isIntegral rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hxi hN
  by_cases hx0 : x = 0
  · exact ⟨∅, by simp, fun strict D _ => hx0 ▸ w112430 O strict D⟩
  set F := (minpoly K₀ x).map (algebraMap K₀ M) with hF
  have w295639 : F.Monic := (minpoly.monic hxi).map _
  have w432456 : x ∈ F.roots :=
    (mem_roots w295639.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, w845738⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase w432456).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ M))
    rw [← hF, w845738] at h
    exact (Multiset.nodup_cons.1 h).1
  have w736285 : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic w295639
    rwa [w845738, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases w965006 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine ⟨(F.support ×ˢ F.support).image fun w842588 => F.coeff w842588.1 / F.coeff w842588.2, ?_, ?_⟩
    · intro g hg
      obtain ⟨w842588, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hF, coeff_map, coeff_map]
      exact K₀.div_mem (Subtype.prop _) (Subtype.prop _)
    · intro strict D hD
      refine w797133 simple w560302 O strict D x R hx0 hxR w965006 fun i j => ?_
      rw [← w736285]
      exact w503132 O strict D F i j fun hi hj =>
        hD _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩)
  simp only [not_forall, not_le] at w965006
  obtain ⟨y₁, w585051, hy₁⟩ := w965006
  obtain ⟨y₀, w849833, w159613⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 w585051⟩
  rw [Multiset.mem_toFinset] at w849833
  have w855199 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => w159613 y (Multiset.mem_toFinset.2 hy)
  have w179607 : y₀ ≠ x := fun h => hxR (h ▸ w849833)
  have hlt : O.valuation (x - y₀) < O.valuation x := (w855199 y₁ w585051).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := w305471 M O hO x y₀ R w849833 w179607 w855199
  rw [← w736285, hF, derivative_map, eval_map_algebraMap] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have w579870 : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, w579870, ha⟩
  have w506986 : (minpoly K₀ a).natDegree < N := by
    rw [← hN]
    exact (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) w579870).trans_lt (natDegree_derivative_lt hf1)
  obtain ⟨w937242, w424119, w913155⟩ := ih _ w506986 a hai rfl
  have : FiniteDimensional K₀ (adjoin K₀ {a}) := adjoin.finiteDimensional hai
  have : Module.Free K₀ (adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  have hL : ∀ c ∈ adjoin K₀ {a}, ∃ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₀) ∧
      ∀ strict D, (∀ g ∈ Ξ, w352120 O strict D g) → w352120 O strict D c := by
    intro c hc
    refine ih _ ?_ c ((isIntegral_iff (x := (⟨c, hc⟩ : adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _)) rfl
    calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : adjoin K₀ {a})).natDegree := by rw [minpoly_eq]
      _ ≤ Module.finrank K₀ (adjoin K₀ {a}) := minpoly.natDegree_le _
      _ < N := (adjoin.finrank hai).trans_lt w506986
  choose! w106531 w843819 w471352 using hL
  set G := (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod with hG
  have w932139 : ∀ i, G.coeff i ∈ adjoin K₀ {a} := by
    intro i
    have e : G = (((minpoly K₀ x).map (algebraMap K₀ (adjoin K₀ {a}))).comp
        (X + C (⟨a, mem_adjoin_simple_self K₀ a⟩ : adjoin K₀ {a}))).map (algebraMap (adjoin K₀ {a}) M) := by
      rw [hG, ← w067854, ← w736285, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have w737398 : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 w179607.symm ((Valuation.zero_iff _).1 hva.symm)
  refine ⟨w937242 ∪ (G.support ×ˢ G.support).biUnion fun w842588 => w106531 (G.coeff w842588.1 / G.coeff w842588.2), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · exact w424119 g hg
    · obtain ⟨w842588, -, hg⟩ := Finset.mem_biUnion.1 hg
      exact w843819 _ ((adjoin K₀ {a}).div_mem (w932139 _) (w932139 _)) g hg
  intro strict D hD
  have w594274 := w913155 strict D fun g hg => hD g (Finset.mem_union_left _ hg)
  refine w971993 O strict D x a hx0 (hva.trans_lt hlt) ?_ w594274
  refine w797133 simple w560302 O strict D (x - a) (R.map fun y => y - a) w737398 ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact w855199 y hy
  · exact w503132 O strict D G i j fun hi hj =>
      w471352 _ ((adjoin K₀ {a}).div_mem (w932139 i) (w932139 j)) strict D fun g hg =>
        hD g (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, hg⟩))

end w439130.V.v651840
