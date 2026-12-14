import P.M36082
import P.M21359
import P.M83040
import P.M65292

namespace w439130.w733592.w044958

open w439130.V w439130.V.w052580 w805626

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w215154 {p : ℕ} (τ : Fin p → K) (D D' : Derivation k K K)
    (h : ∀ i, D (τ i) = D' (τ i)) {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range τ)) : D y = D' y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]

theorem w294142 {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i =>
      (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  set E := IntermediateField.adjoin k (Set.range τ)
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ind : AlgebraicIndependent k τ' := AlgebraicIndependent.of_comp E.val hτ
  refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
  obtain ⟨y, hy⟩ := y
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact isAlgebraic_algebraMap (⟨τ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range τ'))
  | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range τ')) x)
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ h => exact h.inv
  | mul x y _ _ hx hy => exact hx.mul hy

theorem w662440 (w908336 : v893284) (w960514 : v719383) [CharZero k] {Y : v827334 k K}
    (Δ : w546665 Y) {p m : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (hF : Δ.w778047 m τ f) :
    AlgebraicIndependent k τ ∧ ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := by
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : v440608 k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, v440608 k m τ (f i.succ) = g i • v440608 k m τ (f 0) := hgf
  set W : w187923 k K p m := PiTensorProduct.tprod K fun _ => w172914 k p τ with hW
  have w462571 : ∀ y, v440608 k m τ y = y • W := fun _ => rfl
  have w547309 : W ≠ 0 := fun h => h0 (by rw [w462571, h, smul_zero])
  have w029106 : f 0 ≠ 0 := fun h => h0 (by rw [w462571, h, zero_smul])
  have w596599 : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [w462571, w462571, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right w547309)
  have w792287 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [w596599 i, mul_div_cancel_right₀ _ w029106]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have w789970 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := w732596 (⊥ : IntermediateField k K) (f i) fun O hO =>
        w190391 Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [w792287]
      exact div_mem (w789970 _) (w789970 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (w960514 k K p).1 τ fun h => w547309 ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  exact ⟨hτ, fun i => w732596 _ (f i) fun O hO =>
    w538785 w908336 w960514 Δ τ hτ (f i) O
      (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
      (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))⟩

end w439130.w733592.w044958

namespace w439130.w733592

open w439130.V w439130.V.w052580 w419072 w044958

theorem w328344 : w993690 := by
  intro w908336 w960514 k K _ _ _ _ Y Δ p m τ f w423081
  classical
  obtain ⟨hτ, hf⟩ := w662440 w908336 w960514 Δ τ f w423081
  set E := IntermediateField.adjoin k (Set.range τ) with w730890
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hτ' : IsTranscendenceBasis k τ' := w294142 τ hτ
  obtain ⟨-, D₀, -, w341762, -, -⟩ := w908336 k K ⊤ E p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have w162527 : ∀ a i, D₀ a (τ i) = if a = i then 1 else 0 := w341762
  refine ⟨hτ, hf, D₀, w162527, fun O w257862 => ?_⟩
  choose t c z w501155 w833458 hc heq using fun i => w423081.2.2 i O w257862
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin p => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨u, D, w281942, w512329, w632629, w513829⟩ := w908336 k K O E p τ' T w257862 hτ'
  have w303564 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := w512329
  have w602171 : v882934 D₀ u = v882934 D u := by
    unfold v882934
    congr 1
    ext a i
    simp only [Matrix.of_apply]
    rw [w215154 τ (D₀ a) (D a) (fun i => by rw [w162527, w303564]) (w281942 i)]
  set J := v882934 D u with w094489
  have w797304 : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := fun i =>
    IntermediateField.adjoin.mono k _ _ Set.subset_union_left (w281942 i)
  obtain ⟨-, w000881⟩ := w960514 k K p
  obtain ⟨ev, w000881⟩ := w000881 m D
  have hf' : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (v882934 D (z i a e) / J) := fun i => by
    rw [w652939 D ev w000881 τ w303564 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
  have w353089 : O.valuation J ≠ 0 := (map_ne_zero _).2 w632629
  have w922698 : ∀ i a e j, O.valuation (z i a e j) ^ (w501155 i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := w833458 i a e j
    cases hl : w501155 i a e j with
    | none => simp
    | some w403562 =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (w435171 Δ O w257862 h) _
      · simp [hw]
  have w094685 : ∀ i a e, O.valuation (v882934 D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 w353089)]
    exact (w513829 _ fun j => hT i a e j).1
  have w424001 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (w501155 i a e j).elim 0 Δ.weight) *
      O.valuation (v882934 D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => w922698 i a e j) (pow_le_one' (w094685 i a e) _)
  refine ⟨u, ?_⟩
  rw [w602171]
  by_cases hunit : ∀ i, O.valuation (u i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := v983619 O Δ.w124439 c z (fun i a e j => (w501155 i a e j).elim 0 Δ.weight)
      (fun i a e => v882934 D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using w424001 i a e⟩
    refine ⟨1, w797304, w632629, one_ne_zero, fun i => ?_, Or.inl ⟨hunit, rfl⟩⟩
    rw [hf']
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u i₀ ≠ 0 := fun h0 => w632629 (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, w867179, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u i₀, hu0, hlt⟩
      · refine ⟨(u i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let w767388 : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.w148481 O j x ∧ y = x ^ Δ.weight j)
    have w908846 : ∀ i a e, ∃ y, w767388 y ∧ (∏ j, O.valuation (z i a e j) ^ (w501155 i a e j).elim 0 Δ.weight) *
        O.valuation (v882934 D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := w833458 i a e j
        cases hl : w501155 i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some w403562 =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight w403562, ⟨x, hx1, Or.inr ⟨w403562, hx, rfl⟩⟩, by simpa [hw] using w424001 i a e⟩
          replace hj := lt_of_le_of_ne (w435171 Δ O w257862 hlj) hj
          refine ⟨z i a e j ^ Δ.weight w403562, ⟨z i a e j, hj, Or.inr ⟨w403562, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (w501155 i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (w094685 i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (w501155 i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact w961601 _ (fun j' => w922698 i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight w403562) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (v882934 D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 w353089)]
          exact (w513829 _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(v882934 D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, w986095, hy0, hy⟩ := v983619 O Δ.w124439 c z (fun i a e j => (w501155 i a e j).elim 0 Δ.weight)
      (fun i a e => v882934 D (z i a e) / J) hc w767388 (x₀ ^ Δ.level) (pow_ne_zero _ w867179)
      ⟨x₀, hx₀, Or.inl rfl⟩ w908846
    refine ⟨y, w797304, w632629, hy0, fun i => ?_, Or.inr w986095⟩
    rw [hf']
    exact hy i

end w439130.w733592
