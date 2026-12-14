module
public import P.M95185

public section

namespace w387988.w514921

open NumberField IsDedekindDomain Module Polynomial

private lemma w340914 {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {S T : Set α} (hT : T.Finite) (hST : S ⊆ T) :
    ∑ᶠ a ∈ S, f a ≤ ∑ᶠ a ∈ T, f a := by
  rw [finsum_mem_eq_finite_toFinset_sum f (hT.subset hST), finsum_mem_eq_finite_toFinset_sum f hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 hST)
    fun a _ _ => hf a

private lemma w120434 {α ι : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {A : Set α} {B : ι → Set α} (s : Finset ι) (hA : A.Finite)
    (hB : ∀ i ∈ s, (B i).Finite) :
    ∑ᶠ a ∈ A ∪ ⋃ i ∈ s, B i, f a ≤
      ∑ᶠ a ∈ A, f a + ∑ i ∈ s, ∑ᶠ a ∈ B i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : (A ∪ ⋃ i ∈ s, B i).Finite :=
      hA.union (s.finite_toSet.biUnion fun i hi => hB i (Finset.mem_insert_of_mem hi))
    have w913280 := hB j (Finset.mem_insert_self j s)
    have hU : A ∪ ⋃ i ∈ insert j s, B i = (A ∪ ⋃ i ∈ s, B i) ∪ B j := by
      rw [Finset.set_biUnion_insert, Set.union_left_comm, Set.union_comm (B j)]
    have hsum := finsum_mem_union_inter (f := f) hs w913280
    have w133056 : 0 ≤ ∑ᶠ a ∈ (A ∪ ⋃ i ∈ s, B i) ∩ B j, f a :=
      finsum_nonneg fun a => finsum_nonneg fun _ => hf a
    have := ih fun i hi => hB i (Finset.mem_insert_of_mem hi)
    rw [hU, Finset.sum_insert hj]
    linarith

variable {F : Type} [Field F] [NumberField F]

private lemma w949976 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite := by
  refine (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹).subset fun v w573381 => ?_
  rw [HeightOneSpectrum.Support, Set.mem_ofPred_eq, Valuation.one_lt_val_iff _ (inv_ne_zero hy),
    inv_inv]
  exact w573381

private lemma w670604 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≤ WithZero.exp (-2)}.Finite :=
  (w949976 hy).subset fun v w573381 =>
    lt_of_le_of_lt (b := WithZero.exp (-2)) w573381 (by simp)

private lemma w848680 (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using HeightOneSpectrum.valuation_le_one (K := F) v (n : 𝓞 F)

private lemma w973963 {g : ℤ[X]} {x : F} (hx : aeval x g = 0) {i : ℤ}
    (hi : g.eval i ≠ 0) : x - (i : F) ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  apply hi
  rw [← eq_intCast (algebraMap ℤ F), aeval_algebraMap_apply, coe_aeval_eq_eval,
    eq_intCast] at hx
  exact_mod_cast hx

private lemma w937623 {g : ℤ[X]} {x : F} (hx : aeval x g = 0)
    (v : HeightOneSpectrum (𝓞 F)) (hlc : v.valuation F (g.leadingCoeff : F) = 1) :
    v.valuation F x ≤ 1 := by
  by_contra! h
  have hlt : v.valuation F (∑ k ∈ Finset.range g.natDegree, (g.coeff k : F) * x ^ k) <
      v.valuation F ((g.leadingCoeff : F) * x ^ g.natDegree) := by
    rw [map_mul, hlc, one_mul, map_pow]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (zero_lt_one.trans h).ne') fun k hk => ?_
    rw [map_mul, map_pow]
    calc v.valuation F (g.coeff k : F) * v.valuation F x ^ k ≤ v.valuation F x ^ k :=
          mul_le_of_le_one_left' (w848680 v _)
      _ < _ := pow_lt_pow_right₀ h (Finset.mem_range.1 hk)
  rw [aeval_eq_sum_range, Finset.sum_range_succ] at hx
  simp only [zsmul_eq_mul, coeff_natDegree] at hx
  have h0 := Valuation.map_add_eq_of_lt_right _ hlt
  rw [hx, map_zero, map_mul, hlc, one_mul, map_pow] at h0
  exact pow_ne_zero _ (zero_lt_one.trans h).ne' h0.symm

private lemma w101455 {g : ℤ[X]} {x : F} {J : ℕ} {D : ℤ}
    (hD : g.leadingCoeff * g.discr ∣ D) (hx : aeval x g = 0)
    (w907166 : ∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ w711968 D (g.eval (i : ℤ)))
    (w820612 : w776571) :
    {v : HeightOneSpectrum (𝓞 F) |
        1 < v.valuation F x ∨ v.valuation F (aeval x (w596286 J)) < 1} ⊆
      {v | v.valuation F (D : F) < 1} ∪
        ⋃ i ∈ Finset.range J, {v | v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)} := by
  intro v w573381
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  by_cases w675665 : v.valuation F (D : F) = 1
  swap
  · exact Or.inl ((w848680 v D).lt_of_ne w675665)
  have hlc : v.valuation F (g.leadingCoeff : F) = 1 := by
    obtain ⟨m, rfl⟩ := (dvd_mul_right _ _).trans hD
    refine le_antisymm (w848680 v _) ?_
    rw [← w675665, Int.cast_mul, map_mul]
    exact mul_le_of_le_one_right' (w848680 v _)
  have hxv := w937623 hx v hlc
  have hle (i : ℕ) : v.valuation F (x - (i : F)) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le hxv (by exact_mod_cast w848680 v i))
  rcases w573381 with w573381 | w573381
  · exact absurd hxv w573381.not_ge
  simp only [w596286, map_prod, map_sub, aeval_X, map_natCast] at w573381
  obtain ⟨i, hi, w731994⟩ : ∃ i ∈ Finset.range J, v.valuation F (x - (i : F)) ≠ 1 := by
    by_contra! h
    exact w573381.ne (Finset.prod_eq_one h)
  obtain ⟨w713276, w462571⟩ := w907166 i (Finset.mem_range.1 hi)
  refine Or.inr ⟨i, hi, ?_⟩
  exact_mod_cast w820612 F g x i D v hx hD w713276 w462571 (by exact_mod_cast (hle i).lt_of_ne w731994) w675665

theorem w203278 : w414172 := by
  intro w177808 hInt w820612 F _ _ g x J D hD0 hD hx w907166
  have w713276 (i : ℕ) (hi : i ∈ Finset.range J) : x - (i : F) ≠ 0 := by
    simpa using w973963 hx (w907166 i (Finset.mem_range.1 hi)).1
  have w463900 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hsub := w101455 hD hx w907166 w820612
  have hA := w949976 (F := F) (Int.cast_ne_zero.2 hD0)
  have hB (i : ℕ) (hi : i ∈ Finset.range J) := w670604 (w713276 i hi)
  calc w372658 (w596286 J) x
      ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (D : F) < 1),
            Real.log (Ideal.absNorm v.asIdeal) +
          ∑ i ∈ Finset.range J, ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
            (_ : v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)),
              Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        unfold w372658
        gcongr
        exact (w340914 w463900 (hA.union ((Finset.range J).finite_toSet.biUnion hB))
          hsub).trans (w120434 w463900 _ hA hB)
    _ = w166684 (D : F) + ∑ i ∈ Finset.range J, w282313 (x - (i : F)) := by
        rw [add_div, Finset.sum_div]
        rfl
    _ ≤ _ := add_le_add (hInt F _ hD0) (Finset.sum_le_sum fun i hi => w177808 F _ (w713276 i hi))

end w387988.w514921
