import P.M82773
import P.M61942
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField E291425 Pointwise Classical
noncomputable section
variable {κ Φ L σ ι : Type} [Field κ] [Field Φ] [Field L] [Algebra κ Φ]

structure w897359 [Fintype σ] [Fintype ι] (j : Φ →+* L) (π : σ → ι) (x : σ → Φ) (lam : σ → L) : Prop where
  rel : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0
  gen : Subfield.closure (Set.range j ∪ Set.range lam) = ⊤
  trdeg : Algebra.trdeg j.fieldRange L + Fintype.card ι = Fintype.card σ

def w204350 (κ : Type) {Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] (l : List (Finset Φ)) : ℕ :=
  if Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, w089809 c then sSup {N | ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
    (lam : (Σ i : Fin l.length, l.get i) → L), w897359 j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
      Module.finrank (adjoin κ (Set.range lam)) L = N} else 0

def wt (l : List (Finset Φ)) (v : w877358 κ Φ) : ℕ := w204350 κ (l.map (w564173 v))

theorem w527777 (v : w877358 κ Φ) (a : Finset Φ) : a.sup v.val ≤ WithZero.exp (v798554 v a) := by
  by_cases h : a.sup v.val = 0
  · rw [h]; exact zero_le
  · rw [v798554, WithZero.exp_log h]

theorem w842657 (v : w877358 κ Φ) {a : Finset Φ} (h : w089809 a) :
    ∃ x ∈ a, x ≠ 0 ∧ a.sup v.val = v.val x := by
  obtain ⟨y, hy, hy0⟩ := h
  obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup a ⟨y, hy⟩ v.val
  refine ⟨x, hx, ?_, hxe⟩
  rintro rfl
  have : v.val y ≤ a.sup v.val := Finset.le_sup hy
  rw [hxe, map_zero] at this
  exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))

theorem w571773 (v : w877358 κ Φ) {a : Finset Φ} {x : Φ} (h : x ∈ Submodule.span κ (a : Set Φ)) : v.w961495 x (-v798554 v a) := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    show v.val y ≤ WithZero.exp (-(-v798554 v a))
    rw [neg_neg]
    exact le_trans (Finset.le_sup (f := v.val) hy) (w527777 v a)
  | zero => exact v.w874764 _
  | add y z _ _ hy hz => exact hy.add hz
  | smul c y _ hy => exact hy.smul c

theorem w735181 (v : w877358 κ Φ) {a : Finset Φ} (h : w089809 a) : ∃ x ∈ a, x ≠ 0 ∧ v.v121985 x = -v798554 v a := by
  obtain ⟨x, hx, hx0, he⟩ := w842657 v h
  exact ⟨x, hx, hx0, by rw [w877358.v121985, v798554, he]⟩

theorem w824894 (v : w877358 κ Φ) {a b : Finset Φ} (ha : w089809 a) (hb : w089809 b) :
    w089809 (a * b) ∧ v798554 v (a * b) = v798554 v a + v798554 v b := by
  obtain ⟨x, hx, hx0, hxe⟩ := w842657 v ha
  obtain ⟨y, hy, hy0, w446436⟩ := w842657 v hb
  refine ⟨⟨x * y, Finset.mul_mem_mul hx hy, mul_ne_zero hx0 hy0⟩, ?_⟩
  have hs : (a * b).sup v.val = a.sup v.val * b.sup v.val := by
    apply le_antisymm
    · apply Finset.sup_le
      intro z hz
      obtain ⟨x', hx', y', hy', rfl⟩ := Finset.mem_mul.1 hz
      rw [map_mul]
      exact mul_le_mul' (Finset.le_sup (f := v.val) hx') (Finset.le_sup (f := v.val) hy')
    · rw [hxe, w446436, ← map_mul]
      exact Finset.le_sup (f := v.val) (Finset.mul_mem_mul hx hy)
  have hxv : v.val x ≠ 0 := by simpa using hx0
  have hyv : v.val y ≠ 0 := by simpa using hy0
  rw [v798554, v798554, v798554, hs, hxe, w446436, WithZero.log_mul hxv hyv]

theorem w952146 (v : w877358 κ Φ) {a : Finset Φ} (ha : w089809 a) (n : ℕ) : w089809 (a ^ n) ∧ v798554 v (a ^ n) = n * v798554 v a := by
  induction n with
  | zero =>
    refine ⟨⟨1, by simp, one_ne_zero⟩, ?_⟩
    simp [v798554, ← Finset.singleton_one]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := w824894 v ih.1 ha
    rw [pow_succ]
    refine ⟨h1, ?_⟩
    rw [h2, ih.2]; push_cast; ring

theorem w008988 (v : w877358 κ Φ) {a : Finset Φ} (ha : w089809 a) : w089809 (w564173 v a) := by
  obtain ⟨x, hx, hx0, hxo⟩ := w735181 v ha
  have hu0 : v.w405995 ^ v798554 v a ≠ 0 := zpow_ne_zero _ v.w366030
  have hu : x * v.w405995 ^ v798554 v a ≠ 0 := mul_ne_zero hx0 hu0
  have w472461 : v.v121985 (x * v.w405995 ^ v798554 v a) = 0 := by
    rw [v.v232594 hx0 hu0, w877358.w674486, hxo, w877358.w732602]; ring
  have w107972 : v.val (x * v.w405995 ^ v798554 v a) = 1 := by
    rw [v.v994837 hu, w472461]; rfl
  have hinv : v.val (x * v.w405995 ^ v798554 v a)⁻¹ = 1 := by rw [map_inv₀, w107972, inv_one]
  have hm : x * v.w405995 ^ v798554 v a ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 w107972.le
  have hmi : (x * v.w405995 ^ v798554 v a)⁻¹ ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 hinv.le
  refine ⟨v040221 v (x * v.w405995 ^ v798554 v a), Finset.mem_image_of_mem _ hx, ?_⟩
  rw [v040221, dif_pos hm]
  intro h0
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  apply (IsLocalRing.mem_maximalIdeal _).1 h0
  exact ⟨⟨⟨_, hm⟩, ⟨_, hmi⟩, Subtype.ext (mul_inv_cancel₀ hu), Subtype.ext (inv_mul_cancel₀ hu)⟩, rfl⟩

theorem w394895 (E : Subfield L) (μ : σ → L) (x : L)
    (hx : x ∈ Subfield.closure ((E : Set L) ∪ Set.range μ)) :
    ∃ P Q : MvPolynomial σ E, aeval μ Q ≠ 0 ∧ x * aeval μ Q = aeval μ P := by
  rw [Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have key : ∀ w ∈ Subring.closure ((E : Set L) ∪ Set.range μ),
      ∃ P : MvPolynomial σ E, aeval μ P = w := by
    intro w hw
    have h1 : Subring.closure ((E : Set L) ∪ Set.range μ) =
        (Algebra.adjoin E (Set.range μ)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure]
      congr 2
      ext t
      constructor
      · intro ht
        exact ⟨⟨t, ht⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.2
    rw [h1] at hw
    have hw' : w ∈ Algebra.adjoin E (Set.range μ) := hw
    rw [Algebra.adjoin_range_eq_range_aeval] at hw'
    obtain ⟨P, hP⟩ := hw'
    exact ⟨P, hP⟩
  obtain ⟨P, hP⟩ := key y hy
  obtain ⟨Q, hQ⟩ := key z hz
  by_cases w333658 : z = 0
  · exact ⟨0, 1, by simp, by simp [w333658]⟩
  · exact ⟨P, Q, by rw [hQ]; exact w333658, by rw [hQ, hP, div_mul_cancel₀ _ w333658]⟩

theorem w878750 (E : Subfield L) (μ : σ → L) (s : Finset ι) (g : ι → L)
    (hg : ∀ i ∈ s, g i ∈ Subfield.closure ((E : Set L) ∪ Set.range μ)) :
    ∃ D : MvPolynomial σ E, aeval μ D ≠ 0 ∧
      ∀ i ∈ s, ∃ P : MvPolynomial σ E, aeval μ D * g i = aeval μ P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨D, hD, hDs⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    obtain ⟨P, Q, hQ, hPQ⟩ :=
      w394895 E μ (g a) (hg a (Finset.mem_insert_self a s))
    refine ⟨D * Q, by rw [map_mul]; exact mul_ne_zero hD hQ, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨D * P, by rw [map_mul, map_mul, ← hPQ]; ring⟩
    · obtain ⟨R, hR⟩ := hDs i hi
      exact ⟨R * Q, by rw [map_mul, map_mul, ← hR]; ring⟩

theorem w163963 (E F : Subfield L) (h : E ≤ F) (μ : σ → L)
    (hμ : AlgebraicIndependent F μ) (f : ι → L) (hf : ∀ i, f i ∈ F)
    (hli : LinearIndependent E f) (s : Finset ι) (P : ι → MvPolynomial σ E)
    (hsum : ∑ i ∈ s, aeval μ (P i) * f i = 0) : ∀ i ∈ s, P i = 0 := by
  let φ : E →+* F := Subfield.inclusion h
  let Q : MvPolynomial σ F := ∑ i ∈ s, C (⟨f i, hf i⟩ : F) * map φ (P i)
  have hQ : aeval μ Q = 0 := by
    rw [← hsum]
    simp only [Q, map_sum, map_mul, aeval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    simp only [aeval_def, eval₂_map]
    rfl
  have w307765 : Q = 0 := hμ (by rw [hQ, map_zero])
  intro i hi
  refine MvPolynomial.ext _ _ fun α => ?_
  have h2 : ∑ j ∈ s, (⟨f j, hf j⟩ : F) * φ ((P j).coeff α) = 0 := by
    have := congrArg (fun q : MvPolynomial σ F => q.coeff α) w307765
    simpa [Q, coeff_sum, coeff_C_mul, coeff_map] using this
  have h3 := congrArg (fun t : F => (t : L)) h2
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, ZeroMemClass.coe_zero] at h3
  have hc : ∑ j ∈ s, ((P j).coeff α) • f j = 0 := by
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have := linearIndependent_iff'.mp hli s (fun j => (P j).coeff α) hc i hi
  simpa using this

theorem w149824 (E F : Subfield L) (h : E ≤ F) (μ : σ → L)
    (hμ : AlgebraicIndependent F μ) (f : ι → L) (hf : ∀ i, f i ∈ F)
    (hli : LinearIndependent E f) :
    LinearIndependent (Subfield.closure ((E : Set L) ∪ Set.range μ)) f := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨D, hD, hDs⟩ := w878750 E μ s (fun j => (g j : L)) (fun j _ => (g j).2)
  choose! P hP using hDs
  have hg' : ∑ j ∈ s, (g j : L) * f j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    rfl
  have hsum : ∑ j ∈ s, aeval μ (P j) * f j = 0 := by
    have h1 : ∑ j ∈ s, aeval μ D * ((g j : L) * f j) = 0 := by
      rw [← Finset.mul_sum, hg', mul_zero]
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, hP j hj]
  have h0 := w163963 E F h μ hμ f hf hli s P hsum i hi
  have h4 : aeval μ D * (g i : L) = 0 := by rw [hP i hi, h0, map_zero]
  have h5 : (g i : L) = 0 := (mul_eq_zero.mp h4).resolve_left hD
  exact Subtype.ext h5

theorem w784126 (K F : Subfield L) (μ : σ → L) (hμK : ∀ s, μ s ∈ K)
    (S : Submodule K L) (hS : FiniteDimensional K S) (w875129 : ∀ x ∈ F, x ∈ S) :
    ∀ y ∈ Subfield.closure ((F : Set L) ∪ Set.range μ), y ∈ S := by
  let A := Algebra.adjoin K (F : Set L)
  have w001722 : Subalgebra.toSubmodule A ≤ S := by
    rw [Algebra.adjoin_eq_span]
    have hc : (Submonoid.closure (F : Set L) : Set L) = F :=
      congrArg SetLike.coe (Submonoid.closure_eq F.toSubmonoid)
    rw [hc]
    exact Submodule.span_le.mpr w875129
  have hA : FiniteDimensional K (Subalgebra.toSubmodule A) := Submodule.finiteDimensional_of_le w001722
  have hA' : FiniteDimensional K A := hA
  have hinv : ∀ x ∈ A, x⁻¹ ∈ A := fun x hx => by
    have h1 : IsAlgebraic K (⟨x, hx⟩ : A) := Algebra.IsAlgebraic.isAlgebraic _
    obtain ⟨p, hp, hpx⟩ := h1
    refine A.inv_mem_of_algebraic (x := ⟨x, hx⟩) ⟨p, hp, ?_⟩
    have h2 := Polynomial.aeval_algHom_apply A.val (⟨x, hx⟩ : A) p
    rw [hpx, map_zero] at h2
    exact h2
  let w476376 := A.toIntermediateField hinv
  have hle : Subfield.closure ((F : Set L) ∪ Set.range μ) ≤ w476376.toSubfield := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨s, rfl⟩)
    · exact Algebra.subset_adjoin hx
    · exact A.algebraMap_mem (⟨μ s, hμK s⟩ : K)
  intro y hy
  exact w001722 (hle hy)

theorem w106862 (E F : Subfield L) (h : E ≤ F) (μ : σ → L) (hμ : AlgebraicIndependent F μ) :
    (Subfield.closure (E ∪ Set.range μ)).relfinrank (Subfield.closure (F ∪ Set.range μ)) = E.relfinrank F := by
  have w152082 : E ≤ Subfield.closure ((E : Set L) ∪ Set.range μ) :=
    fun x hx => Subfield.subset_closure (Or.inl hx)
  have hKM : Subfield.closure ((E : Set L) ∪ Set.range μ) ≤
      Subfield.closure ((F : Set L) ∪ Set.range μ) :=
    Subfield.closure_mono (Set.union_subset_union_left _ (fun x hx => h hx))
  rw [Subfield.relfinrank_eq_finrank_of_le hKM, Subfield.relfinrank_eq_finrank_of_le h]
  let b := Module.Basis.ofVectorSpace E (Subfield.extendScalars h)
  let f : Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h) → L :=
    fun i => ((b i : Subfield.extendScalars h) : L)
  have hf : ∀ i, f i ∈ F := fun i => (b i).2
  have hli : LinearIndependent E f :=
    b.linearIndependent.map' (Subfield.extendScalars h).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have w022724 := w149824 E F h μ hμ f hf hli
  let g : Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h) →
      Subfield.extendScalars hKM :=
    fun i => ⟨f i, Subfield.subset_closure (Or.inl (hf i))⟩
  have hg : LinearIndependent (Subfield.closure ((E : Set L) ∪ Set.range μ)) g :=
    LinearIndependent.of_comp (Subfield.extendScalars hKM).val.toLinearMap w022724
  by_cases hfin : Finite (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h))
  · have := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h))
    have hS : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range f)
    have w875129 : ∀ x ∈ F, x ∈ Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Set.range f) := by
      intro x hx
      have hx' := b.sum_repr ⟨x, hx⟩
      have hx'' := congrArg (fun t : Subfield.extendScalars h => (t : L)) hx'
      simp only [AddSubmonoidClass.coe_finsetSum] at hx''
      rw [← hx'']
      refine Submodule.sum_mem _ fun i _ => ?_
      have hm : (((b.repr ⟨x, hx⟩ i) • b i : Subfield.extendScalars h) : L) =
          (⟨(b.repr ⟨x, hx⟩ i : L), w152082 (b.repr ⟨x, hx⟩ i).2⟩ :
            Subfield.closure ((E : Set L) ∪ Set.range μ)) • f i := by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [hm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have w477261 := w784126 (Subfield.closure ((E : Set L) ∪ Set.range μ)) F μ
      (fun s => Subfield.subset_closure (Or.inr ⟨s, rfl⟩)) _ hS w875129
    have hle : Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra ≤
        Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f) :=
      fun y hy => w477261 y hy
    have hM : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra) :=
      Submodule.finiteDimensional_of_le hle
    have hM' : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subfield.extendScalars hKM) := hM
    apply le_antisymm
    · calc Module.finrank _ (Subfield.extendScalars hKM)
          = Module.finrank (Subfield.closure ((E : Set L) ∪ Set.range μ))
              (Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra) := rfl
        _ ≤ Module.finrank (Subfield.closure ((E : Set L) ∪ Set.range μ))
              (Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f)) :=
            Submodule.finrank_mono hle
        _ ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h)) :=
            finrank_range_le_card f
        _ = Module.finrank E (Subfield.extendScalars h) := (Module.finrank_eq_card_basis b).symm
    · rw [Module.finrank_eq_card_basis b]
      exact hg.fintype_card_le_finrank
  · have h1 : ¬ Module.Finite E (Subfield.extendScalars h) :=
      fun hh => hfin (Module.Finite.finite_basis b)
    have h2 : ¬ Module.Finite (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subfield.extendScalars hKM) := fun hh => hfin hg.finite
    rw [Module.finrank_of_not_finite h1, Module.finrank_of_not_finite h2]
theorem w008099 {F ι Γ Γ' : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] (v : Valuation F Γ) (w : Valuation F Γ') (h : v.IsEquiv w)
    (s : Finset ι) (f : ι → F) : ∃ c : F, (s.sup fun i => v (f i)) = v c ∧ (s.sup fun i => w (f i)) = w c := by
  classical
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨0, ?_, ?_⟩
    · rw [hs, Finset.sup_empty, map_zero]; exact le_antisymm bot_le zero_le
    · rw [hs, Finset.sup_empty, map_zero]; exact le_antisymm bot_le zero_le
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) hs
  refine ⟨f i, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun i => v (f i)) hi),
    le_antisymm (Finset.sup_le fun j hj => (h (f j) (f i)).mp (hmax j hj))
      (Finset.le_sup (f := fun i => w (f i)) hi)⟩
theorem w728664 (O : ValuationSubring Φ) (P Q : MvPolynomial σ Φ) :
    ((P * Q).support.sup fun α => O.valuation ((P * Q).coeff α)) =
      (P.support.sup fun α => O.valuation (P.coeff α)) * Q.support.sup fun α => O.valuation (Q.coeff α) := by
  classical
  let L := FractionRing (MvPolynomial σ Φ)
  let x : σ → L := fun s => algebraMap (MvPolynomial σ Φ) L (X s)
  have hx : AlgebraicIndependent Φ x :=
    (MvPolynomial.algebraicIndependent_X _ _ : AlgebraicIndependent Φ (X : σ → MvPolynomial σ Φ)).map'
      (f := IsScalarTower.toAlgHom Φ (MvPolynomial σ Φ) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, w494166⟩ := w776436 O x hx
  let w : Valuation Φ O'.ValueGroup := O'.valuation.comap (algebraMap Φ L)
  have hw : ∀ a, w a = O'.valuation (algebraMap Φ L a) := fun a => rfl
  have heq : O.valuation.IsEquiv w := by
    apply Valuation.isEquiv_of_val_le_one
    intro a
    rw [O.valuation_le_one_iff, hw, O'.valuation_le_one_iff, ← ValuationSubring.mem_comap, hcomap]
  obtain ⟨c1, w936119, w712850⟩ := w008099 O.valuation w heq (P * Q).support (P * Q).coeff
  obtain ⟨c2, w254570, w258490⟩ := w008099 O.valuation w heq P.support P.coeff
  obtain ⟨w915672, w782225, w330745⟩ := w008099 O.valuation w heq Q.support Q.coeff
  rw [w936119, w254570, w782225, ← map_mul, heq.eq_iff, map_mul, ← w712850, ← w258490, ← w330745]
  simp only [hw]
  rw [← w494166, ← w494166, ← w494166, map_mul, map_mul]
theorem w339217 (v : w877358 κ Φ) (x : w770264 v) (h : IsLocalRing.residue (w770264 v) x ≠ 0) :
    v.val (x : Φ) = 1 := by
  have hx : v.val (x : Φ) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : w770264 v) : Φ) * ((u⁻¹ : (w770264 v)ˣ) : w770264 v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (w770264 v)ˣ) : w770264 v) : Φ) ≤ 1 := ((u⁻¹ : (w770264 v)ˣ) : w770264 v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : w770264 v) : Φ) * v.val (((u⁻¹ : (w770264 v)ˣ) : w770264 v) : Φ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem w986248 (v : w877358 κ Φ) {ι : Type} (x : ι → w770264 v)
    (hx : AlgebraicIndependent κ fun i => IsLocalRing.residue (w770264 v) (x i)) :
    AlgebraicIndependent κ fun o : Option ι => o.elim v.w405995 fun i => (x i : Φ) := by
  let φ : MvPolynomial ι κ →+* w770264 v := eval₂Hom ((algebraMap κ Φ).codRestrict (w770264 v) (w509576 v)) x
  have hA : ∀ Q : MvPolynomial ι κ, ((φ Q : w770264 v) : Φ) = aeval (fun i => (x i : Φ)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι κ, IsLocalRing.residue (w770264 v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (w770264 v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin κ (Set.range fun i => (x i : Φ)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun w713276 => w339217 v _ fun h0 => w713276 ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.w405995 < 1 := by
    rw [v.w275531, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin κ (Set.range fun i => (x i : Φ))),
      v.val (Polynomial.aeval v.w405995 p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin κ (Set.range fun i => (x i : Φ))),
      p.natDegree = n → Polynomial.aeval v.w405995 p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra w713276
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.w405995 p =
        Polynomial.aeval v.w405995 p.divX * v.w405995 + ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.w405995 p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.w366030] using hp
      have w795580 : p.natDegree ≠ 0 := fun h =>
        w713276 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply w713276
      rw [← e, h2, hc]
      simp
    · have w183632 : ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 w183632
      have hlt : v.val (Polynomial.aeval v.w405995 p.divX * v.w405995) <
          v.val ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem w015297 (v : w877358 κ Φ) : Algebra.trdeg κ (v949032 v) + 1 ≤ Algebra.trdeg κ Φ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (v949032 v)
  have hsurj : ∀ r : v949032 v, ∃ y : w770264 v, IsLocalRing.residue (w770264 v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent κ fun i : s => IsLocalRing.residue (w770264 v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (w770264 v) (x i)) = ((↑) : s → v949032 v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (w986248 v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h

section
variable [Algebra κ L] (j : Φ →ₐ[κ] L)
theorem w404477 (w : w877358 κ L) (a b : Φ) :
    ∃ c, w.v121985 (j c) = w.v121985 (j a) + w.v121985 (j b) := by
  by_cases ha : a = 0
  · exact ⟨b, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  exact ⟨a * b, by rw [map_mul, w.v232594 ((map_ne_zero j).2 ha) ((map_ne_zero j).2 hb)]⟩

theorem w816927 (w : w877358 κ L) (h : ∃ a, w.v121985 (j a) ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ (∃ b, w.v121985 (j b) = e) ∧ ∀ a, (e : ℤ) ∣ w.v121985 (j a) := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ b, w.v121985 (j b) = n := by
    obtain ⟨a, ha⟩ := h
    refine ⟨(w.v121985 (j a)).natAbs, Int.natAbs_pos.2 ha, ?_⟩
    rcases Int.natAbs_eq (w.v121985 (j a)) with h1 | h1
    · exact ⟨a, h1⟩
    · exact ⟨a⁻¹, by rw [map_inv₀, w.w926864]; omega⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun a => ?_⟩
  obtain ⟨b, hb⟩ := (Nat.find_spec hex).2
  have w022898 : 0 < Nat.find hex := (Nat.find_spec hex).1
  obtain ⟨c, hc⟩ := w404477 j w a (b ^ (-(w.v121985 (j a) / (Nat.find hex : ℤ))))
  rw [map_zpow₀, w.w674486, hb] at hc
  have hr : w.v121985 (j c) = w.v121985 (j a) % (Nat.find hex : ℤ) := by rw [hc, Int.emod_def]; ring
  have h0 : 0 ≤ w.v121985 (j a) % (Nat.find hex : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : w.v121985 (j a) % (Nat.find hex : ℤ) < Nat.find hex := Int.emod_lt_of_pos _ (by omega)
  refine Int.dvd_of_emod_eq_zero ?_
  by_contra w713276
  have ht : ((w.v121985 (j a) % (Nat.find hex : ℤ)).toNat : ℤ) = w.v121985 (j a) % (Nat.find hex : ℤ) :=
    Int.toNat_of_nonneg h0
  have := Nat.find_min hex (m := (w.v121985 (j a) % (Nat.find hex : ℤ)).toNat) (by omega)
  exact this ⟨by omega, c, by rw [hr, ht]⟩
theorem w243721 (w : w877358 κ L) (h : ∃ a, w.v121985 (j a) ≠ 0) : ∃ v e, w070328 j w v e := by
  obtain ⟨e, he, ⟨b, hb⟩, hdvd⟩ := w816927 j w h
  have w681963 : (0 : ℤ) < e := by exact_mod_cast he
  let f : Φ → WithZero (Multiplicative ℤ) := fun a => if a = 0 then 0 else WithZero.exp (-(w.v121985 (j a) / e))
  have w036682 : ∀ x y : Φ, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (w.v121985 (j x)) (w.v121985 (j y)) ≤ w.v121985 (j (x + y)) := by
    intro x y hx hy hxy
    have h1 : w.w961495 (j x) (min (w.v121985 (j x)) (w.v121985 (j y))) := (w.w271392 _).mono (min_le_left _ _)
    have h2 : w.w961495 (j y) (min (w.v121985 (j x)) (w.v121985 (j y))) := (w.w271392 _).mono (min_le_right _ _)
    have h3 := h1.add h2
    rw [← map_add, w.v364476 ((map_ne_zero j).2 hxy)] at h3
    exact h3
  let V : Valuation Φ (WithZero (Multiplicative ℤ)) :=
    { toFun := f
      map_zero' := by simp [f]
      map_one' := by simp [f]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [f, hx]
        by_cases hy : y = 0
        · simp [f, hy]
        simp only [f, mul_eq_zero, hx, hy, or_self, ite_false]
        rw [map_mul, w.v232594 ((map_ne_zero j).2 hx) ((map_ne_zero j).2 hy),
          Int.add_ediv_of_dvd_left (hdvd x), neg_add, WithZero.exp_add]
      map_add_le_max' := by
        intro x y
        by_cases hxy : x + y = 0
        · simp [f, hxy]
        by_cases hx : x = 0
        · simp [f, hx]
        by_cases hy : y = 0
        · simp [f, hy]
        simp only [f, hx, hy, hxy, ite_false]
        rcases le_total (w.v121985 (j x)) (w.v121985 (j y)) with hle | hle
        · have := w036682 x y hx hy hxy
          rw [min_eq_left hle] at this
          exact le_max_of_le_left (WithZero.exp_le_exp.2 (neg_le_neg (Int.ediv_le_ediv w681963 this)))
        · have := w036682 x y hx hy hxy
          rw [min_eq_right hle] at this
          exact le_max_of_le_right (WithZero.exp_le_exp.2 (neg_le_neg (Int.ediv_le_ediv w681963 this))) }
  have hV : ∀ a, V a = f a := fun a => rfl
  have w055743 : b ≠ 0 := by
    rintro rfl
    simp at hb
    omega
  refine ⟨⟨V, ?_, ?_⟩, e, he, fun a => ?_⟩
  · intro n
    by_cases hn : n = 0
    · exact ⟨0, by rw [hV, hn]; simp [f]⟩
    refine ⟨b ^ (-(WithZero.log n)), ?_⟩
    rw [hV]
    simp only [f, zpow_ne_zero _ w055743, ite_false, map_zpow₀, w.w674486, hb]
    rw [Int.mul_ediv_cancel _ (by omega), neg_neg, WithZero.exp_log hn]
  · intro c hc
    rw [hV]
    simp [f, hc]
  · by_cases ha : a = 0
    · simp [ha]
    show w.v121985 (j a) = e * -WithZero.log (V a)
    rw [hV]
    simp only [f, ha, ite_false, WithZero.log_exp, neg_neg]
    rw [Int.mul_ediv_cancel' (hdvd a)]
def v878938 (μ : σ → L) (w : w877358 κ L) (v : w877358 κ Φ) (e : ℕ) (ψ : v949032 v →ₐ[κ] v949032 w) : Prop :=
  w070328 j w v e ∧ (∀ a, ψ (v040221 v a) = v040221 w (j a)) ∧ (∀ s, w.w961495 (μ s) 0) ∧
    AlgebraicIndependent ψ.fieldRange fun s => v040221 w (μ s)
variable {j} {μ : σ → L} (hgen : Subfield.closure (Set.range j ∪ Set.range μ) = ⊤)
include hgen
omit hgen in
theorem w489362 {M : Type} [Field M] [Algebra κ M] (u : w877358 κ M) (x : M) :
    x ∈ w770264 u ↔ x = 0 ∨ 0 ≤ u.v121985 x := by
  rw [Valuation.mem_valuationSubring_iff, ← u.w000389, u.w520643]

omit hgen in
theorem w004712 {w : w877358 κ L} {v : w877358 κ Φ} {e : ℕ} (h : w070328 j w v e) (a : Φ) :
    j a ∈ w770264 w ↔ a ∈ w770264 v := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  rw [w489362, w489362, map_eq_zero, h.2 a,
    mul_nonneg_iff_of_pos_left he]

omit hgen in
theorem w958490 {M : Type} [Field M] [Algebra κ M] (u : w877358 κ M) (x : w770264 u) :
    v040221 u x = IsLocalRing.residue (w770264 u) x := by
  simp [v040221, x.2]

omit hgen in
theorem w444889 {M : Type} [Field M] [Algebra κ M] (u : w877358 κ M) (x : w770264 u) :
    x ∈ IsLocalRing.maximalIdeal (w770264 u) ↔ u.val x < 1 := by
  have h := (Valuation.isEquiv_valuation_valuationSubring u.val) 1 (x : M)
  rw [map_one, map_one] at h
  rw [ValuationSubring.valuation_lt_one_iff, ← not_le, ← not_le, h]

omit hgen in
theorem w250585 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (f : Φ →+* L)
    (u : Valuation L Γ) (v0 : Valuation Φ (WithZero (Multiplicative ℤ))) (hle : ∀ a b, v0 a ≤ v0 b ↔ u (f a) ≤ u (f b))
    (w342299 : ∀ x, ∃ b, u x = u (f b)) :
    ∃ w : Valuation L (WithZero (Multiplicative ℤ)), (∀ a, w (f a) = v0 a) ∧ ∀ x y, w x ≤ w y ↔ u x ≤ u y := by
  choose b hb using w342299
  have key : ∀ x y, v0 (b x) ≤ v0 (b y) ↔ u x ≤ u y := fun x y => by rw [hle, ← hb, ← hb]
  have kf : ∀ x a, v0 (b x) = v0 a ↔ u x = u (f a) := fun x a => by
    rw [le_antisymm_iff, le_antisymm_iff, hle, hle, ← hb]
  refine ⟨{ toFun := (fun x => v0 (b x)), map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ },
    ?_, ?_⟩
  · show v0 (b 0) = 0
    rw [← v0.map_zero, kf]
    simp
  · show v0 (b 1) = 1
    rw [← v0.map_one, kf]
    simp
  · intro x y
    show v0 (b (x * y)) = v0 (b x) * v0 (b y)
    rw [← v0.map_mul, kf, map_mul f, map_mul u, map_mul u, ← hb, ← hb]
  · intro x y
    show v0 (b (x + y)) ≤ max (v0 (b x)) (v0 (b y))
    rcases le_total (v0 (b x)) (v0 (b y)) with h | h
    · rw [max_eq_right h, key]
      rw [key] at h
      exact (u.map_add x y).trans (max_le h le_rfl)
    · rw [max_eq_left h, key]
      rw [key] at h
      exact (u.map_add x y).trans (max_le le_rfl h)
  · intro a
    show v0 (b (f a)) = v0 a
    rw [kf]
  · intro x y
    exact key x y

theorem w434043 (hμ : AlgebraicIndependent j.fieldRange μ) (v : w877358 κ Φ) :
    ∃ w : Valuation L (WithZero (Multiplicative ℤ)), (∀ a, w (j a) = v.val a) ∧
      ∀ P : MvPolynomial σ Φ, w (eval₂ j.toRingHom μ P) = P.support.sup fun α => v.val (P.coeff α) := by
  let _ : Algebra Φ L := j.toRingHom.toAlgebra
  have hμ' : AlgebraicIndependent Φ μ := by
    rw [algebraicIndependent_iff]
    intro p hp
    let e : Φ →+* j.fieldRange :=
      j.toRingHom.codRestrict j.fieldRange fun a => AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
    apply map_injective e e.injective
    rw [map_zero]
    apply algebraicIndependent_iff.1 hμ
    rw [aeval_def, eval₂_map]
    exact hp
  obtain ⟨O, hO, hg⟩ := w776436 (w770264 v) μ hμ'
  have hg' : ∀ P : MvPolynomial σ Φ, O.valuation (eval₂ j.toRingHom μ P) =
      P.support.sup fun α => O.valuation (j (P.coeff α)) := hg
  have h1 : ∀ a, v.val a ≤ 1 ↔ O.valuation (j a) ≤ 1 := fun a => by
    rw [ValuationSubring.valuation_le_one_iff, ← Valuation.mem_valuationSubring_iff]
    change _ ↔ algebraMap Φ L a ∈ O
    rw [← ValuationSubring.mem_comap, hO]
  have hle : ∀ a b, v.val a ≤ v.val b ↔ O.valuation (j.toRingHom a) ≤ O.valuation (j.toRingHom b) :=
    fun a b => by
    change _ ↔ O.valuation (j a) ≤ O.valuation (j b)
    by_cases hb : b = 0
    · subst hb
      simp
    · have hb1 : v.val b ≠ 0 := by simpa using hb
      have hb2 : O.valuation (j b) ≠ 0 := by simpa using hb
      rw [← div_le_one₀ (zero_lt_iff.2 hb1), ← div_le_one₀ (zero_lt_iff.2 hb2), ← map_div₀ v.val,
        ← map_div₀ O.valuation, ← map_div₀ j, h1]
  have w920755 : ∀ P : MvPolynomial σ Φ, ∃ c, O.valuation (eval₂ j.toRingHom μ P) = O.valuation (j c) :=
    fun P => by
    rcases P.support.eq_empty_or_nonempty with h | h
    · exact ⟨0, by rw [hg', h, Finset.sup_empty, map_zero, map_zero, bot_eq_zero]⟩
    · obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup _ h fun α => O.valuation (j (P.coeff α))
      exact ⟨_, by rw [hg', hα]⟩
  have w342299 : ∀ x, ∃ c, O.valuation x = O.valuation (j.toRingHom c) := fun x => by
    have hx : x ∈ Subfield.closure (Set.range j ∪ Set.range μ) := by rw [hgen]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
    have hR : Subring.closure (Set.range j ∪ Set.range μ) ≤ (eval₂Hom j.toRingHom μ).range := by
      rw [Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨C a, by simp⟩
      · exact ⟨X s, by simp⟩
    obtain ⟨P, rfl⟩ := hR hy
    obtain ⟨Q, rfl⟩ := hR hz
    obtain ⟨c, hc⟩ := w920755 P
    obtain ⟨d, hd⟩ := w920755 Q
    refine ⟨c / d, ?_⟩
    change _ = O.valuation (j (c / d))
    rw [map_div₀ O.valuation, map_div₀ j, map_div₀ O.valuation]
    exact congrArg₂ (· / ·) hc hd
  obtain ⟨w, hw1, w503105⟩ := w250585 j.toRingHom O.valuation v.val hle w342299
  refine ⟨w, hw1, fun P => ?_⟩
  rcases P.support.eq_empty_or_nonempty with h | h
  · rw [MvPolynomial.support_eq_empty.1 h]
    simp
  · obtain ⟨α, hα, hsup⟩ := Finset.exists_mem_eq_sup _ h fun α => O.valuation (j (P.coeff α))
    have e1 : w (eval₂ j.toRingHom μ P) = w (j.toRingHom (P.coeff α)) := by
      apply le_antisymm <;> rw [w503105, hg', hsup] <;> exact le_rfl
    rw [e1, hw1]
    symm
    apply le_antisymm (Finset.sup_le fun β hβ => ?_) (Finset.le_sup (f := fun α => v.val (P.coeff α)) hα)
    have := Finset.le_sup (f := fun α => O.valuation (j (P.coeff α))) hβ
    rw [hsup] at this
    exact (hle _ _).2 this

theorem w491607 (hμ : AlgebraicIndependent j.fieldRange μ) (v : w877358 κ Φ) : ∃ w ψ, v878938 j μ w v 1 ψ := by
  obtain ⟨w, hw1, w503105⟩ := w434043 hgen hμ v
  have w121965 : ∀ a, w (j a) = v.val a := hw1
  have hsurj : Function.Surjective w := fun γ => by
    obtain ⟨a, ha⟩ := v.surj γ
    exact ⟨j a, (w121965 a).trans ha⟩
  have hconst : ∀ c : κ, c ≠ 0 → w (algebraMap κ L c) = 1 := fun c hc => by
    rw [← j.commutes c]
    exact (w121965 _).trans (v.const c hc)
  obtain ⟨W, w133151⟩ : ∃ W : w877358 κ L, ∀ x, W.val x = w x := ⟨⟨w, hsurj, hconst⟩, fun _ => rfl⟩
  have hL : w070328 j W v 1 := ⟨one_pos, fun a => by simp [w877358.v121985, w133151, w121965]⟩
  obtain ⟨ψ, hψ⟩ := w802534 j hL
  have w415612 : ∀ s, W.w961495 (μ s) 0 := fun s => by
    have := w503105 (X s)
    simp [support_X] at this
    rw [w877358.w961495, w133151, this]
    simp
  refine ⟨W, ψ, hL, hψ, w415612, ?_⟩
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra w307765
  have hμs : ∀ s, μ s ∈ w770264 W := fun s =>
    (Valuation.mem_valuationSubring_iff _ _).2 ((W.w000389).1 (w415612 s))
  let w957165 : w770264 v →+* w770264 W :=
    j.toRingHom.restrict (w770264 v) (w770264 W) fun a ha => (w004712 hL a).2 ha
  let m : σ → w770264 W := fun s => ⟨μ s, hμs s⟩
  let hh : w770264 v →+* ψ.fieldRange := (ψ.toRingHom.comp (IsLocalRing.residue (w770264 v))).codRestrict
    ψ.fieldRange fun a => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have w136683 : Function.Surjective hh := by
    rintro ⟨c, hc⟩
    obtain ⟨r, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    exact ⟨a, rfl⟩
  obtain ⟨P0, hP0⟩ := map_surjective hh w136683 Q
  have hcomp : (IsLocalRing.residue (w770264 W)).comp w957165 = (algebraMap ψ.fieldRange (v949032 W)).comp hh := by
    ext a
    show IsLocalRing.residue (w770264 W) (w957165 a) = ψ (IsLocalRing.residue (w770264 v) a)
    rw [← w958490, ← w958490, hψ]
    rfl
  have hres : IsLocalRing.residue (w770264 W) (eval₂Hom w957165 m P0) = 0 := by
    rw [map_eval₂Hom, hcomp, ← hQ, ← hP0, aeval_def, eval₂_map, coe_eval₂Hom]
    congr 1
    funext s
    exact (w958490 W (m s)).symm
  rw [IsLocalRing.residue_eq_zero_iff, w444889] at hres
  have w107972 : ((eval₂Hom w957165 m P0 : w770264 W) : L) = eval₂ j.toRingHom μ (map (w770264 v).subtype P0) := by
    rw [eval₂_map]
    exact map_eval₂Hom w957165 m (w770264 W).subtype P0
  rw [w133151, w107972, w503105] at hres
  obtain ⟨α, hα⟩ := ne_zero_iff.1 w307765
  have hα' : hh (P0.coeff α) = Q.coeff α := by rw [← hP0, coeff_map]
  have hr : IsLocalRing.residue (w770264 v) (P0.coeff α) ≠ 0 := fun h0 => by
    apply hα
    rw [← hα']
    apply Subtype.ext
    show ψ (IsLocalRing.residue (w770264 v) (P0.coeff α)) = 0
    rw [h0, map_zero]
  have ha0 : (P0.coeff α : Φ) ≠ 0 := fun h0 => hr (by
    rw [show P0.coeff α = 0 from Subtype.ext h0, map_zero])
  have hv1 : 1 ≤ v.val (P0.coeff α) := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, w444889, not_lt] at hr
    exact hr
  have hmem : α ∈ (map (w770264 v).subtype P0).support := by
    rw [mem_support_iff, coeff_map]
    exact ha0
  have := Finset.le_sup (f := fun α => v.val ((map (w770264 v).subtype P0).coeff α)) hmem
  simp only [coeff_map] at this
  exact absurd (lt_of_le_of_lt (hv1.trans this) hres) (lt_irrefl 1)
omit hgen in
theorem w666612 {K : Type} [Field K] [Algebra κ K] (v : w877358 κ K) (a : K) (ha : a ∈ w770264 v) :
    v040221 v a = IsLocalRing.residue (w770264 v) ⟨a, ha⟩ := by
  simp [v040221, ha]

omit hgen in
theorem w755563 {K : Type} [Field K] [Algebra κ K] (v : w877358 κ K) (a : K) :
    a ∈ w770264 v ↔ v.w961495 a 0 := by
  rw [w877358.w000389]; exact Valuation.mem_valuationSubring_iff _ _

omit hgen in
theorem w520559 {w : w877358 κ L} {v : w877358 κ Φ} {e : ℕ} (h : w070328 j w v e) (a : Φ) (n : ℤ) :
    v.w961495 a n ↔ w.w961495 (j a) (e * n) := by
  by_cases ha : a = 0
  · simp [ha]
  have w110581 : j a ≠ 0 := (map_ne_zero j).2 ha
  rw [v.v364476 ha, w.v364476 w110581, h.2 a]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  constructor
  · intro hn; exact mul_le_mul_of_nonneg_left hn he.le
  · intro hn; exact le_of_mul_le_mul_left hn he

omit hgen in
theorem w366227 {w : w877358 κ L} {v : w877358 κ Φ} {e : ℕ} {ψ : v949032 v →ₐ[κ] v949032 w}
    (h : v878938 j μ w v e ψ) (Q : MvPolynomial σ Φ) (hQ : ∀ α, v.w961495 (Q.coeff α) 0) :
    ∃ (w340002 : MvPolynomial σ (v949032 v)) (hm : eval₂ j.toRingHom μ Q ∈ w770264 w),
      (∀ α, w340002.coeff α = v040221 v (Q.coeff α)) ∧
      IsLocalRing.residue (w770264 w) ⟨_, hm⟩ = eval₂ ψ.toRingHom (fun s => v040221 w (μ s)) w340002 := by
  obtain ⟨Q', hQ'⟩ : Q ∈ Set.range (MvPolynomial.map (w770264 v).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 hc
    exact ⟨⟨_, (w755563 v _).2 (hQ α)⟩, rfl⟩
  have hj : ∀ a : w770264 v, j a ∈ w770264 w := fun a => (w755563 w _).2 (by
    have := (w520559 h.1 a 0).1 ((w755563 v _).1 a.2)
    simpa using this)
  let w389807 : w770264 v →+* w770264 w := (j.toRingHom.comp (w770264 v).subtype).codRestrict (w770264 w) hj
  let w355724 : σ → w770264 w := fun s => ⟨μ s, (w755563 w _).2 (h.2.2.1 s)⟩
  have he : eval₂ j.toRingHom μ Q = (w770264 w).subtype (eval₂ w389807 w355724 Q') := by
    rw [MvPolynomial.eval₂_comp_left, ← hQ', MvPolynomial.eval₂_map]; rfl
  have hm : eval₂ j.toRingHom μ Q ∈ w770264 w := by rw [he]; exact (eval₂ w389807 w355724 Q').2
  refine ⟨MvPolynomial.map (IsLocalRing.residue (w770264 v)) Q', hm, ?_, ?_⟩
  · intro α
    rw [MvPolynomial.coeff_map, ← hQ', MvPolynomial.coeff_map]
    exact (w666612 v _ (Q'.coeff α).2).symm
  · have h1 : (IsLocalRing.residue (w770264 w)).comp w389807 = ψ.toRingHom.comp (IsLocalRing.residue (w770264 v)) := by
      ext a
      have := h.2.1 a
      rw [w666612 v _ a.2, w666612 w _ (hj a)] at this
      exact this.symm
    have h2 : (IsLocalRing.residue (w770264 w)) ∘ w355724 = fun s => v040221 w (μ s) := by
      funext s; exact (w666612 w _ (w355724 s).2).symm
    rw [MvPolynomial.eval₂_map, ← h1, ← h2, ← MvPolynomial.eval₂_comp_left]
    congr 1
    exact Subtype.ext he

omit hgen in
theorem w301461 {w : w877358 κ L} {v : w877358 κ Φ} {e : ℕ} {ψ : v949032 v →ₐ[κ] v949032 w}
    (h : v878938 j μ w v e ψ) (Q : MvPolynomial σ Φ) (hQ : ∀ α, v.w961495 (Q.coeff α) 0) (α₀ : σ →₀ ℕ)
    (h1 : Q.coeff α₀ = 1) : w.val (eval₂ j.toRingHom μ Q) = 1 := by
  obtain ⟨w340002, hm, hc, hr⟩ := w366227 h Q hQ
  have hQb : w340002 ≠ 0 := by
    intro h0
    have := hc α₀
    rw [h0, h1, w666612 v 1 (w770264 v).one_mem] at this
    change (0 : v949032 v) = IsLocalRing.residue (w770264 v) 1 at this
    simp at this
  let f : v949032 v →+* ψ.fieldRange :=
    (ψ.toRingHom).codRestrict ψ.fieldRange (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have w713276 : eval₂ ψ.toRingHom (fun s => v040221 w (μ s)) w340002 ≠ 0 := by
    have hfi : Function.Injective (MvPolynomial.map (σ := σ) f) := MvPolynomial.map_injective _ f.injective
    have : eval₂ ψ.toRingHom (fun s => v040221 w (μ s)) w340002 = aeval (fun s => v040221 w (μ s)) (MvPolynomial.map f w340002) := by
      rw [aeval_def, MvPolynomial.eval₂_map]; rfl
    rw [this]
    intro h0
    apply hQb
    apply hfi
    rw [map_zero]
    apply h.2.2.2
    rw [h0, map_zero]
  rw [← hr] at w713276
  have hu : IsUnit (⟨_, hm⟩ : w770264 w) := by
    by_contra w247376
    exact w713276 ((IsLocalRing.residue_eq_zero_iff _).2 w247376)
  obtain ⟨u, hu⟩ := hu
  have a1 : w.val ((u : w770264 w) : L) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 (u : w770264 w).2
  have a2 : w.val (((u⁻¹ : (w770264 w)ˣ) : w770264 w) : L) ≤ 1 :=
    (Valuation.mem_valuationSubring_iff _ _).1 ((u⁻¹ : (w770264 w)ˣ) : w770264 w).2
  have a3 : w.val ((u : w770264 w) : L) * w.val (((u⁻¹ : (w770264 w)ˣ) : w770264 w) : L) = 1 := by
    rw [← map_mul]
    have : ((u : w770264 w) : L) * (((u⁻¹ : (w770264 w)ˣ) : w770264 w) : L) = 1 :=
      congrArg (fun x : w770264 w => (x : L)) u.mul_inv
    rw [this, map_one]
  have : eval₂ j.toRingHom μ Q = ((u : w770264 w) : L) := by rw [hu]
  rw [this]
  have w560602 := mul_le_mul' (le_refl (w.val ((u : w770264 w) : L))) a2
  rw [a3, mul_one] at w560602
  exact le_antisymm a1 w560602

omit hgen in
theorem w018115 (v : w877358 κ Φ) (P : MvPolynomial σ Φ) (hP : P ≠ 0) :
    ∃ α₀ ∈ P.support, (∀ α ∈ P.support, v.v121985 (P.coeff α₀) ≤ v.v121985 (P.coeff α)) ∧
      (∀ α, v.w961495 ((C (P.coeff α₀)⁻¹ * P).coeff α) 0) ∧ (C (P.coeff α₀)⁻¹ * P).coeff α₀ = 1 := by
  have hs : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨α₀, hα₀, w159613⟩ := P.support.exists_min_image (fun α => v.v121985 (P.coeff α)) hs
  have hc0 : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hα₀
  refine ⟨α₀, hα₀, w159613, fun α => ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul]
    by_cases hα : P.coeff α = 0
    · simp [hα]
    rw [v.v364476 (mul_ne_zero (inv_ne_zero hc0) hα), v.v232594 (inv_ne_zero hc0) hα, w877358.w926864]
    have := w159613 α (MvPolynomial.mem_support_iff.2 hα)
    omega
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0]

omit hgen in
theorem w957486 {w : w877358 κ L} {v : w877358 κ Φ} {e : ℕ} {ψ : v949032 v →ₐ[κ] v949032 w}
    (h : v878938 j μ w v e ψ) (P : MvPolynomial σ Φ) (hP : P ≠ 0) :
    ∃ α₀ ∈ P.support, (∀ α ∈ P.support, v.v121985 (P.coeff α₀) ≤ v.v121985 (P.coeff α)) ∧
      eval₂ j.toRingHom μ P ≠ 0 ∧ w.v121985 (eval₂ j.toRingHom μ P) = e * v.v121985 (P.coeff α₀) := by
  obtain ⟨α₀, hα₀, w159613, hQ, h1⟩ := w018115 v P hP
  have hc0 : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hα₀
  have hu := w301461 h _ hQ α₀ h1
  have w089491 : eval₂ j.toRingHom μ (C (P.coeff α₀)⁻¹ * P) = j (P.coeff α₀)⁻¹ * eval₂ j.toRingHom μ P := by
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]; rfl
  rw [w089491] at hu
  have w713276 : eval₂ j.toRingHom μ P ≠ 0 := by
    intro h0; rw [h0, mul_zero, map_zero] at hu; exact zero_ne_one hu
  refine ⟨α₀, hα₀, w159613, w713276, ?_⟩
  have hjc : j (P.coeff α₀)⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hc0)
  have h0 : w.v121985 (j (P.coeff α₀)⁻¹ * eval₂ j.toRingHom μ P) = 0 := by
    unfold w877358.v121985; rw [hu]; simp
  rw [w.v232594 hjc w713276, h.1.2, w877358.w926864, mul_neg] at h0
  linarith

theorem w739365 (x : L) : ∃ P Q : MvPolynomial σ Φ,
    eval₂ j.toRingHom μ P / eval₂ j.toRingHom μ Q = x := by
  have hx : x ∈ Subfield.closure (Set.range j ∪ Set.range μ) := by rw [hgen]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hle : Subring.closure (Set.range j ∪ Set.range μ) ≤ (eval₂Hom j.toRingHom μ).range := by
    rw [Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨C a, by simp⟩
    · exact ⟨X s, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem w873717 {w : w877358 κ L} {v : w877358 κ Φ} {e : ℕ} {ψ : v949032 v →ₐ[κ] v949032 w}
    (h : v878938 j μ w v e ψ) : e = 1 := by
  have hdvd : ∀ P : MvPolynomial σ Φ, eval₂ j.toRingHom μ P ≠ 0 →
      (e : ℤ) ∣ w.v121985 (eval₂ j.toRingHom μ P) := by
    intro P hP
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP
    obtain ⟨α₀, -, -, -, h1⟩ := w957486 h P hP0
    rw [h1]; exact dvd_mul_right _ _
  obtain ⟨P, Q, hPQ⟩ := w739365 hgen w.w405995
  have hu := w.w366030
  rw [← hPQ] at hu
  obtain ⟨hP, hQ⟩ := div_ne_zero_iff.1 hu
  have h1 : w.v121985 w.w405995 = 1 := w.w732602
  rw [← hPQ, w.w620740 hP hQ] at h1
  have h2 : (e : ℤ) ∣ 1 := h1 ▸ dvd_sub (hdvd P hP) (hdvd Q hQ)
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  exact_mod_cast h3

theorem w979312 {w : w877358 κ L} {v : w877358 κ Φ} {e : ℕ} {ψ : v949032 v →ₐ[κ] v949032 w}
    (h : v878938 j μ w v e ψ) (P : MvPolynomial σ Φ) (n : ℤ) :
    w.w961495 (eval₂ j.toRingHom μ P) n ↔ ∀ α, v.w961495 (P.coeff α) n := by
  have he := w873717 hgen h
  by_cases hP : P = 0
  · subst hP; simp
  obtain ⟨α₀, hα₀, w159613, w713276, w472461⟩ := w957486 h P hP
  rw [he, Nat.cast_one, one_mul] at w472461
  rw [w.v364476 w713276, w472461]
  constructor
  · intro hn α
    by_cases hα : P.coeff α = 0
    · simp [hα]
    rw [v.v364476 hα]
    exact hn.trans (w159613 α (MvPolynomial.mem_support_iff.2 hα))
  · intro w264725
    exact (v.v364476 (MvPolynomial.mem_support_iff.1 hα₀)).1 (w264725 α₀)

theorem w293994 {w w' : w877358 κ L} {v : w877358 κ Φ} {e e' : ℕ} {ψ : v949032 v →ₐ[κ] v949032 w}
    {ψ' : v949032 v →ₐ[κ] v949032 w'} (h : v878938 j μ w v e ψ) (h' : v878938 j μ w' v e' ψ') : w' = w := by
  have hP : ∀ P : MvPolynomial σ Φ, eval₂ j.toRingHom μ P ≠ 0 →
      w'.v121985 (eval₂ j.toRingHom μ P) = w.v121985 (eval₂ j.toRingHom μ P) := by
    intro P w713276
    have h1 := (w979312 hgen h' P (w.v121985 _)).2 ((w979312 hgen h P _).1 (w.w271392 _))
    have h2 := (w979312 hgen h P (w'.v121985 _)).2 ((w979312 hgen h' P _).1 (w'.w271392 _))
    rw [w'.v364476 w713276] at h1
    rw [w.v364476 w713276] at h2
    omega
  apply w877358.ext
  apply Valuation.ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨P, Q, rfl⟩ := w739365 hgen x
  obtain ⟨w773064, w398051⟩ := div_ne_zero_iff.1 hx
  rw [w'.v994837 hx, w.v994837 hx, w'.w620740 w773064 w398051, w.w620740 w773064 w398051, hP P w773064, hP Q w398051]

theorem w275117 {w : w877358 κ L} {v : w877358 κ Φ} {e : ℕ} {ψ : v949032 v →ₐ[κ] v949032 w}
    (h : v878938 j μ w v e ψ) : Subfield.closure (Set.range ψ ∪ Set.range fun s => v040221 w (μ s)) = ⊤ := by
  rw [eq_top_iff]
  intro r _
  set F := Subfield.closure (Set.range ψ ∪ Set.range fun s => v040221 w (μ s))
  have w000881 : ∀ w340002 : MvPolynomial σ (v949032 v), eval₂ ψ.toRingHom (fun s => v040221 w (μ s)) w340002 ∈ F := by
    intro w340002
    induction w340002 using MvPolynomial.induction_on with
    | C a =>
      have ha : ψ a ∈ F := Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
      simpa using ha
    | add p q hp hq => simpa using F.add_mem hp hq
    | mul_X p s hp =>
      have hs : v040221 w (μ s) ∈ F := Subfield.subset_closure (Or.inr ⟨s, rfl⟩)
      simpa using F.mul_mem hp hs
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨P, Q, hPQ⟩ := w739365 hgen (y : L)
  by_cases hQ : Q = 0
  · have hy : y = 0 := Subtype.ext (by simpa [hQ] using hPQ.symm)
    rw [hy, map_zero]; exact F.zero_mem
  obtain ⟨α₀, -, -, w398051, -⟩ := w957486 h Q hQ
  obtain ⟨α₁, -, -, hQi, w146387⟩ := w018115 v Q hQ
  set c := Q.coeff α₁
  have w734758 := w301461 h _ hQi α₁ w146387
  have w960514 : ∀ R : MvPolynomial σ Φ, eval₂ j.toRingHom μ (C c⁻¹ * R) = j c⁻¹ * eval₂ j.toRingHom μ R := by
    intro R; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]; rfl
  have w595624 : eval₂ j.toRingHom μ (C c⁻¹ * P) = (y : L) * eval₂ j.toRingHom μ (C c⁻¹ * Q) := by
    rw [w960514, w960514, ← hPQ]; field_simp
  have w838858 : eval₂ j.toRingHom μ (C c⁻¹ * Q) ≠ 0 := by
    intro h0; rw [h0, map_zero] at w734758; exact zero_ne_one w734758
  have hPi : ∀ α, v.w961495 ((C c⁻¹ * P).coeff α) 0 := by
    rw [← w979312 hgen h, w877358.w000389, w595624, map_mul, w734758, mul_one]
    exact (Valuation.mem_valuationSubring_iff _ _).1 y.2
  obtain ⟨w497977, w780938, -, w518737⟩ := w366227 h _ hPi
  obtain ⟨w340002, w710219, -, w655215⟩ := w366227 h _ hQi
  have w493931 : IsLocalRing.residue (w770264 w) ⟨_, w710219⟩ ≠ 0 := by
    have hu : IsUnit (⟨_, w710219⟩ : w770264 w) := by
      have hmi : (eval₂ j.toRingHom μ (C c⁻¹ * Q))⁻¹ ∈ w770264 w := by
        rw [Valuation.mem_valuationSubring_iff, map_inv₀, w734758, inv_one]
      exact isUnit_iff_exists_inv.2 ⟨⟨_, hmi⟩, Subtype.ext (mul_inv_cancel₀ w838858)⟩
    exact (hu.map (IsLocalRing.residue (w770264 w))).ne_zero
  have hy : (⟨_, w780938⟩ : w770264 w) = y * ⟨_, w710219⟩ := Subtype.ext w595624
  have hres : IsLocalRing.residue (w770264 w) y =
      IsLocalRing.residue (w770264 w) ⟨_, w780938⟩ / IsLocalRing.residue (w770264 w) ⟨_, w710219⟩ := by
    rw [hy, map_mul, mul_div_cancel_right₀ _ w493931]
  rw [hres, w518737, w655215]
  exact F.div_mem (w000881 _) (w000881 _)


theorem v878938.spec {w v e ψ} (h : v878938 j μ w v e ψ) : e = 1 ∧
    Subfield.closure (Set.range ψ ∪ Set.range fun s => v040221 w (μ s)) = ⊤ ∧
    (∀ (P : MvPolynomial σ Φ) (n : ℤ), w.w961495 (eval₂ j.toRingHom μ P) n ↔ ∀ α, v.w961495 (P.coeff α) n) ∧
    ∀ w' e' ψ', v878938 j μ w' v e' ψ' → w' = w :=
  ⟨w873717 hgen h, w275117 hgen h, fun P n => w979312 hgen h P n,
    fun _ _ _ h' => w293994 hgen h h'⟩
end

section
variable [Fintype σ] [Fintype ι] {j : Φ →+* L} {π : σ → ι} {x : σ → Φ} {lam : σ → L}
theorem w801098 (b : ι → σ) (hb : Function.Injective b) :
    Fintype.card {s // s ∉ Set.range b} + Fintype.card ι = Fintype.card σ := by
  have h1 := Fintype.card_subtype_compl (fun s => s ∈ Set.range b)
  have h2 : Fintype.card {s // s ∈ Set.range b} = Fintype.card ι := Set.card_range_of_injective hb
  have h3 := Fintype.card_subtype_le (fun s => s ∈ Set.range b)
  omega

theorem w771174 (K : Subfield L) {C : Type} (μ : C → L)
    (h : Subfield.closure ((K : Set L) ∪ Set.range μ) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range μ)) L := by
  set A := Algebra.adjoin K (Set.range μ)
  let T : Subfield L :=
    { (Subalgebra.algebraicClosure A L).toSubring with
      inv_mem' := fun y hy => (IsAlgebraic.inv_iff (R := A)).mpr hy }
  have hT : Subfield.closure ((K : Set L) ∪ Set.range μ) ≤ T := by
    rw [Subfield.closure_le]
    rintro y (hy | ⟨c, rfl⟩)
    · have : y = algebraMap A L (algebraMap K A ⟨y, hy⟩) := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
    · have hm : μ c ∈ A := Algebra.subset_adjoin ⟨c, rfl⟩
      have : μ c = algebraMap A L ⟨μ c, hm⟩ := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
  rw [h] at hT
  exact ⟨fun y => hT (Subfield.mem_top y)⟩

theorem w225228 (j : Φ →+* L) (π : σ → ι) (x : σ → Φ) (lam : σ → L) (b : ι → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0) (hrel : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0) :
    Subfield.closure (Set.range j ∪ Set.range lam) =
      Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro y (hy | ⟨s, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · by_cases hs : s ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hs
        have hsum := hrel i
        have hmem : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
        rw [← Finset.add_sum_erase _ _ hmem] at hsum
        have hx : j (x (b i)) ≠ 0 := (map_ne_zero j).mpr (hb i).2
        have heq : lam (b i) = -(∑ s ∈ (Finset.univ.filter fun s => π s = i).erase (b i),
            lam s * j (x s)) * (j (x (b i)))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hx]
          linear_combination hsum
        rw [heq]
        refine Subfield.mul_mem _ (Subfield.neg_mem _ (Subfield.sum_mem _ fun s hs => ?_))
          (Subfield.inv_mem _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩)))
        refine Subfield.mul_mem _ ?_ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        apply Subfield.subset_closure
        right
        refine ⟨⟨s, ?_⟩, rfl⟩
        rintro ⟨k, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨w713276, hpi⟩ := hs
        rw [(hb k).1] at hpi
        exact w713276 (hpi ▸ rfl)
      · exact Subfield.subset_closure (Or.inr ⟨⟨s, hs⟩, rfl⟩)
  · apply Subfield.closure_mono
    apply Set.union_subset_union_right
    rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩

theorem w140555 (b : ι → σ) (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0) : w897359 j π x lam ↔
    (∀ i, ∑ s with π s = i, lam s * j (x s) = 0) ∧
    AlgebraicIndependent j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s) ∧
    Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) = ⊤ := by
  have w521748 : Function.Injective b := fun i k h => by rw [← (hb i).1, ← (hb k).1, h]
  have hcard := w801098 b w521748
  have hK : ((j.fieldRange : Subfield L) : Set L) = Set.range j := RingHom.coe_fieldRange j
  constructor
  · intro h
    have hg := h.gen
    rw [w225228 j π x lam b hb h.rel] at hg
    have halg := w771174 j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s)
      (by rw [hK]; exact hg)
    have w592256 := h.trdeg
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg j.fieldRange L = n :=
      Cardinal.lt_aleph0.mp ((self_le_add_right _ _).trans_lt (by rw [w592256]; exact Cardinal.natCast_lt_aleph0))
    rw [hn] at w592256
    have hn' : n + Fintype.card ι = Fintype.card σ := by exact_mod_cast w592256
    have hnc : n = Fintype.card {s // s ∉ Set.range b} := by omega
    refine ⟨h.rel, ?_, hg⟩
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite j.fieldRange
      (fun s : {s // s ∉ Set.range b} => lam s) (by rw [hn, Cardinal.mk_fintype, hnc])).1
  · rintro ⟨hrel, hind, hg⟩
    refine ⟨hrel, by rw [w225228 j π x lam b hb hrel]; exact hg, ?_⟩
    have hT := hind.isTranscendenceBasis_iff_isAlgebraic.mpr
      (w771174 j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s) (by rw [hK]; exact hg))
    rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
    exact_mod_cast hcard
theorem w540243 (T : Type) :
    AlgebraicIndependent (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom.fieldRange
      (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t)) := by
  have hs : Function.Surjective (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom.rangeRestrictField := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hy
    exact ⟨a, rfl⟩
  exact (MvPolynomial.algebraicIndependent_X T Φ).ringHom_of_comp_eq _ _ hs
    (IsFractionRing.injective (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ))) (by
      ext a
      exact IsScalarTower.algebraMap_apply Φ (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) a)

theorem w432835 (T : Type) :
    Subfield.closure (Set.range (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom ∪
      Set.range (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t))) = ⊤ := by
  set S := Subfield.closure (Set.range (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom ∪
      Set.range (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t)))
  have key : ∀ p : MvPolynomial T Φ, algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      apply Subfield.subset_closure
      left
      refine ⟨a, ?_⟩
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rfl
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p t hp =>
      rw [map_mul]
      exact mul_mem hp (Subfield.subset_closure (Or.inr ⟨t, rfl⟩))
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial T Φ) z
  exact div_mem (key p) (key q)

theorem w791933 (π : σ → ι) (x : σ → Φ) (h : ∀ i, ∃ s, π s = i ∧ x s ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : Algebra κ L)
    (j : Φ →ₐ[κ] L) (lam : σ → L), w897359 j.toRingHom π x lam := by
  choose b hb using h
  let T := {s // s ∉ Set.range b}
  let j := IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))
  let Y : σ → FractionRing (MvPolynomial T Φ) := fun t =>
    if ht : t ∈ Set.range b then 0 else algebraMap (MvPolynomial T Φ) _ (X ⟨t, ht⟩)
  let lam : σ → FractionRing (MvPolynomial T Φ) := fun s => Y s +
    if s ∈ Set.range b then -(∑ t with π t = π s, Y t * j (x t)) / j (x s) else 0
  refine ⟨FractionRing (MvPolynomial T Φ), inferInstance, inferInstance, j, lam, ?_⟩
  have hl : (fun s : T => lam s) = fun t => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t) := by
    funext s
    simp only [lam, Y, s.2, dite_false, ite_false, add_zero]
    rfl
  rw [w140555 b hb, hl]
  refine ⟨?_, w540243 T, w432835 T⟩
  intro i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h2 : ∑ s with π s = i, (if s ∈ Set.range b then -(∑ t with π t = π s, Y t * j (x t)) / j (x s) else 0) * j (x s) =
      -(∑ t with π t = i, Y t * j (x t)) := by
    rw [Finset.sum_eq_single_of_mem (b i) (by simp [(hb i).1])]
    · have hx : j (x (b i)) ≠ 0 := (map_ne_zero_iff _ j.toRingHom.injective).2 (hb i).2
      have hm : b i ∈ Set.range b := ⟨i, rfl⟩
      simp only [hm, ite_true, (hb i).1]
      exact div_mul_cancel₀ _ hx
    · intro s hs w713276
      have hs' : s ∉ Set.range b := by
        rintro ⟨k, rfl⟩
        simp only [Finset.mem_filter] at hs
        rw [(hb k).1] at hs
        exact w713276 (by rw [hs.2])
      simp [hs']
  simp only [lam, add_mul, Finset.sum_add_distrib, h2]
  exact add_neg_cancel _
theorem w766378 {τ : Type} (j₀ : Φ →+* L) (μ : τ → L)
    (hμ : AlgebraicIndependent j₀.fieldRange μ) (hg : Subfield.closure (Set.range j₀ ∪ Set.range μ) = ⊤) :
    ∃ F : FractionRing (MvPolynomial τ Φ) ≃+* L,
      (∀ a, F (algebraMap _ _ (C a : MvPolynomial τ Φ)) = j₀ a) ∧
        ∀ t, F (algebraMap _ _ (X t : MvPolynomial τ Φ)) = μ t := by
  have hinj : Function.Injective (eval₂Hom j₀ μ) := by
    have h1 : (eval₂Hom j₀ μ : MvPolynomial τ Φ →+* L) =
        (aeval μ : MvPolynomial τ j₀.fieldRange →ₐ[j₀.fieldRange] L).toRingHom.comp
          (MvPolynomial.map j₀.rangeRestrictField) := by
      ext <;> simp
      rfl
    rw [h1, RingHom.coe_comp]
    exact (algebraicIndependent_iff_injective_aeval.mp hμ).comp
      (MvPolynomial.map_injective _ j₀.rangeRestrictField.injective)
  let G := IsFractionRing.lift (K := FractionRing (MvPolynomial τ Φ)) hinj
  have hsurj : Function.Surjective G := by
    rw [← RingHom.fieldRange_eq_top_iff, eq_top_iff, ← hg, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨algebraMap _ _ (C a : MvPolynomial τ Φ), by simp only [G, IsFractionRing.lift_algebraMap]; simp⟩
    · exact ⟨algebraMap _ _ (X t : MvPolynomial τ Φ), by simp only [G, IsFractionRing.lift_algebraMap]; simp⟩
  have hbij : Function.Bijective G := ⟨G.injective, hsurj⟩
  refine ⟨RingEquiv.ofBijective G hbij, ?_, ?_⟩ <;> intro _ <;>
    simp only [RingEquiv.ofBijective_apply, G, IsFractionRing.lift_algebraMap] <;> simp
theorem w897359.v633342 {L' : Type} [Field L'] {j' : Φ →+* L'} {w952561 : σ → L'} (hx : ∀ i, ∃ s, π s = i ∧ x s ≠ 0)
    (h : w897359 j π x lam) (h' : w897359 j' π x w952561) : ∃ e : L ≃+* L', (∀ a, e (j a) = j' a) ∧ ∀ s, e (lam s) = w952561 s := by
  choose b hb using hx
  obtain ⟨hrel, hind, hgen⟩ := (w140555 b hb).mp h
  obtain ⟨-, w105903, w728969⟩ := (w140555 b hb).mp h'
  obtain ⟨F, w807590, w783819⟩ := w766378 j _ hind hgen
  obtain ⟨F', w260206, w026812⟩ := w766378 j' _ w105903 w728969
  have w881007 := h'.rel
  let e : L ≃+* L' := F.symm.trans F'
  have he : ∀ a, e (j a) = j' a := by
    intro a
    simp only [e, RingEquiv.trans_apply]
    rw [← w807590 a, RingEquiv.symm_apply_apply, w260206]
  have w559697 : ∀ s, s ∉ Set.range b → e (lam s) = w952561 s := by
    intro s hs
    simp only [e, RingEquiv.trans_apply]
    rw [← w783819 ⟨s, hs⟩, RingEquiv.symm_apply_apply, w026812 ⟨s, hs⟩]
  refine ⟨e, he, fun s => ?_⟩
  by_cases hs : s ∈ Set.range b
  swap
  · exact w559697 s hs
  obtain ⟨i, rfl⟩ := hs
  have hm : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
  have h1 := congrArg e (hrel i)
  have h2 := w881007 i
  rw [map_sum, map_zero] at h1
  simp only [map_mul, he] at h1
  rw [← Finset.add_sum_erase _ _ hm] at h1 h2
  have hS : ∑ s ∈ (Finset.univ.filter (fun s => π s = i)).erase (b i), e (lam s) * j' (x s) =
      ∑ s ∈ (Finset.univ.filter (fun s => π s = i)).erase (b i), w952561 s * j' (x s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [w559697 s]
    rintro ⟨i', rfl⟩
    have hs1 := Finset.mem_of_mem_erase hs
    have w344415 := Finset.ne_of_mem_erase hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hb i').1] at hs1
    exact w344415 (by rw [hs1])
  rw [hS] at h1
  have h3 : e (lam (b i)) * j' (x (b i)) = w952561 (b i) * j' (x (b i)) := by
    linear_combination h1 - h2
  exact mul_right_cancel₀ ((map_ne_zero j').mpr (hb i).2) h3
theorem w103773 {R τ : Type} [CommRing R] (q : MvPolynomial τ R)
    (f : MvPolynomial τ R →ₐ[R] MvPolynomial τ R) (hf : ∀ t, X t - f (X t) ∈ Ideal.span {q})
    (P : MvPolynomial τ R) : P - f P ∈ Ideal.span {q} := by
  have hc : (Ideal.Quotient.mkₐ R (Ideal.span {q})).comp f = Ideal.Quotient.mkₐ R (Ideal.span {q}) := by
    refine MvPolynomial.algHom_ext fun t => ?_
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr (hf t)).symm
  have := congrArg (fun g => g P) hc
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this.symm

theorem w897359.v569334 [Unique ι] (h : w897359 j π x lam) (hx : ∃ s, x s ≠ 0) (P : MvPolynomial σ Φ) :
    eval₂ j lam P = 0 ↔ (∑ s, X s * C (x s)) ∣ P := by
  obtain ⟨s0, hs0⟩ := hx
  have hr : ∑ s, lam s * j (x s) = 0 := by
    have := h.rel default
    rwa [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim (π s) default)] at this
  have hl : eval₂ j lam (∑ s, X s * C (x s)) = 0 := by
    rw [eval₂_sum]; simpa [eval₂_mul, eval₂_X, eval₂_C] using hr
  constructor
  · intro hP
    set b : ι → σ := fun _ => s0 with w860044
    have hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0 := fun i => ⟨Subsingleton.elim _ _, hs0⟩
    have w128787 := ((w140555 b hb).1 h).2.1
    have hmem : ∀ s, s ∈ Set.range b ↔ s = s0 := fun s =>
      ⟨fun ⟨_, hi⟩ => hi.symm, fun hs => ⟨default, hs.symm⟩⟩
    have hind : AlgebraicIndependent j.fieldRange (fun t : {s // s ≠ s0} => lam t.1) :=
      w128787.comp (fun t : {s // s ≠ s0} => (⟨t.1, by rw [hmem]; exact t.2⟩ : {s // s ∉ Set.range b}))
        (fun a c hac => Subtype.ext (by simpa using congrArg Subtype.val hac))
    let r : MvPolynomial {s // s ≠ s0} Φ := -C (x s0)⁻¹ * ∑ t : {s // s ≠ s0}, X t * C (x t.1)
    let g : σ → MvPolynomial {s // s ≠ s0} Φ := fun s => if hs : s = s0 then r else X ⟨s, hs⟩
    let f : MvPolynomial σ Φ →ₐ[Φ] MvPolynomial σ Φ := (rename Subtype.val).comp (aeval g)
    have hsplit : (∑ s, X s * C (x s) : MvPolynomial σ Φ) =
        X s0 * C (x s0) + ∑ t : {s // s ≠ s0}, X t.1 * C (x t.1) :=
      Fintype.sum_eq_add_sum_subtype_ne _ s0
    have hf : ∀ s, X s - f (X s) ∈ Ideal.span {∑ s, X s * C (x s)} := by
      intro s
      by_cases hs : s = s0
      · subst hs
        rw [Ideal.mem_span_singleton']
        refine ⟨C (x s)⁻¹, ?_⟩
        have hc : C (x s)⁻¹ * (X s * C (x s)) = (X s : MvPolynomial σ Φ) := by
          rw [mul_comm, mul_assoc, ← C_mul, mul_inv_cancel₀ hs0, C_1, mul_one]
        simp only [f, g, r, AlgHom.comp_apply, aeval_X, dite_true, map_neg, map_mul, rename_C,
          map_sum, rename_X, hsplit, mul_add, hc]
        ring
      · simp [f, g, hs]
    have h1 := w103773 _ f hf P
    obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.mp h1
    have hfP : eval₂ j lam (f P) = 0 := by
      have : f P = P - Q * ∑ s, X s * C (x s) := by rw [hQ]; ring
      rw [this, eval₂_sub, eval₂_mul, hP, hl, mul_zero, sub_zero]
    have hg0 : aeval g P = 0 := by
      have e1 : eval₂ j lam (f P) = aeval (fun t : {s // s ≠ s0} => lam t.1)
          (map j.rangeRestrictField (aeval g P)) := by
        simp only [f, AlgHom.comp_apply, eval₂_rename, aeval_def, eval₂_map]
        rfl
      rw [e1] at hfP
      have := algebraicIndependent_iff_injective_aeval.mp hind (hfP.trans (map_zero _).symm)
      exact map_injective _ j.rangeRestrictField.injective (this.trans (map_zero _).symm)
    have w942735 : f P = 0 := by simp only [f, AlgHom.comp_apply, hg0, map_zero]
    rw [w942735, sub_zero] at h1
    exact Ideal.mem_span_singleton.mp h1
  · rintro ⟨Q, rfl⟩
    rw [eval₂_mul, hl, zero_mul]
end

section
variable [Fintype σ] [Fintype ι] [Algebra κ L] {j : Φ →ₐ[κ] L} {π : σ → ι} {x : σ → Φ} {lam : σ → L} {l l' : List (Finset Φ)}
open scoped algebraAdjoinAdjoin in
theorem w515579 (y : σ → L) :
    Algebra.trdeg κ (adjoin κ (Set.range y)) ≤ Fintype.card σ ∧
      (AlgebraicIndependent κ y ↔ Algebra.trdeg κ (adjoin κ (Set.range y)) = Fintype.card σ) := by
  set A := Algebra.adjoin κ (Set.range y)
  have hK : Algebra.trdeg κ (adjoin κ (Set.range y)) = Algebra.trdeg κ A := by
    rw [← trdeg_add_eq κ A, trdeg_eq_zero (R := A), add_zero]
  let y' : σ → A := fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hy : (A.val ∘ y') = y := rfl
  have htop : Algebra.adjoin κ (Set.range y') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, ha⟩ -
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x z hx hz ihx ihz => exact Subalgebra.add_mem _ ihx ihz
    | mul x z hx hz ihx ihz => exact Subalgebra.mul_mem _ ihx ihz
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range y')) A := ⟨fun a => by
    have h := isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range y')) (A := A)
      (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin κ (Set.range y'))
    exact h⟩
  have hle : Algebra.trdeg κ A ≤ Fintype.card σ := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ (Set.range y')).trans ?_
    rw [← Cardinal.mk_fintype]
    exact Cardinal.mk_range_le
  rw [hK]
  refine ⟨hle, fun h => le_antisymm hle ?_, fun h => ?_⟩
  · have h' : AlgebraicIndependent κ y' := AlgebraicIndependent.of_comp A.val h
    rw [← Cardinal.mk_fintype]
    exact h'.cardinalMk_le_trdeg
  · have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite κ y'
      (by rw [h, Cardinal.mk_fintype])
    exact hb.1.map' (f := A.val) Subtype.val_injective
theorem w897359.w129178 [Algebra.EssFiniteType κ Φ] (h : w897359 j.toRingHom π x lam) :
    Algebra.EssFiniteType (adjoin κ (Set.range lam)) L ∧ Algebra.trdeg κ L + Fintype.card ι = Algebra.trdeg κ Φ + Fintype.card σ ∧
    (AlgebraicIndependent κ lam ↔ Algebra.trdeg (adjoin κ (Set.range lam)) L + Fintype.card ι = Algebra.trdeg κ Φ) := by
  obtain ⟨-, gen, w592256⟩ := h
  have hE : Algebra.trdeg κ Φ = Algebra.trdeg κ j.fieldRange :=
    (AlgEquiv.ofInjectiveField j).trdeg_eq.trans (by rw [← AlgHom.fieldRange_toSubalgebra]; rfl)
  have w046262 : Algebra.trdeg j.fieldRange L + Fintype.card ι = Fintype.card σ := w592256
  have hL : Algebra.trdeg κ L = Algebra.trdeg κ Φ + Algebra.trdeg j.fieldRange L := by
    rw [hE]; exact (trdeg_add_eq κ j.fieldRange).symm
  have h2 : Algebra.trdeg κ L + Fintype.card ι = Algebra.trdeg κ Φ + Fintype.card σ := by
    rw [hL, add_assoc, w046262]
  have w494919 : Algebra.EssFiniteType κ L := by
    obtain ⟨s, hs⟩ := fg_top κ Φ
    rw [← fg_top_iff]
    refine fg_def.2 ⟨j '' s ∪ Set.range lam, (s.finite_toSet.image _).union (Set.finite_range _), ?_⟩
    rw [eq_top_iff]
    have h1 : Set.range j ⊆ adjoin κ (j '' s ∪ Set.range lam) := by
      rintro _ ⟨a, rfl⟩
      have ha : j a ∈ (adjoin κ (s : Set Φ)).map j := ⟨a, by rw [hs]; trivial, rfl⟩
      rw [adjoin_map] at ha
      exact adjoin.mono _ _ _ Set.subset_union_left ha
    have h3 : Set.range lam ⊆ adjoin κ (j '' s ∪ Set.range lam) := fun z hz => subset_adjoin _ _ (Or.inr hz)
    intro z _
    have hz : z ∈ Subfield.closure (Set.range j.toRingHom ∪ Set.range lam) := by rw [gen]; trivial
    exact (Subfield.closure_le (t := (adjoin κ (j '' s ∪ Set.range lam)).toSubfield)).2 (Set.union_subset h1 h3) hz
  refine ⟨Algebra.EssFiniteType.of_comp κ (adjoin κ (Set.range lam)) L, h2, ?_⟩
  obtain ⟨hle, hiff⟩ := w515579 (κ := κ) lam
  rw [hiff]
  have w081924 := trdeg_add_eq κ (adjoin κ (Set.range lam)) (A := L)
  have hfin : Algebra.trdeg κ L < Cardinal.aleph0 := trdeg_lt_aleph0 κ L
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 hfin
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 ((le_self_add).trans_lt (w081924 ▸ hfin))
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 ((le_add_self).trans_lt (w081924 ▸ hfin))
  obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.1 ((le_self_add).trans_lt (hL ▸ hfin))
  rw [ha, hb, hd] at w081924
  rw [hd, hc] at h2
  rw [ha, hb, hc]
  norm_cast at w081924 h2 ⊢
  omega
theorem w384769 (τ K' : Type) [Field K'] (M : Subfield K') (T : Finset τ) (s0 : τ) (hs0 : s0 ∈ T)
    (μ c : τ → K') (hc : c s0 ≠ 0) (hrel : ∑ s ∈ T, μ s * c s = 0)
    (hM : ∀ s ∈ T, s ≠ s0 → μ s ∈ M) (hcM : ∀ s ∈ T, c s ∈ M) : μ s0 ∈ M := by
  have h1 := Finset.add_sum_erase T (fun s => μ s * c s) hs0
  rw [hrel] at h1
  have h2 : μ s0 = -(∑ s ∈ T.erase s0, μ s * c s) / c s0 := by
    rw [eq_div_iff hc]
    linear_combination h1
  rw [h2]
  refine M.div_mem (M.neg_mem (M.sum_mem fun s hs => ?_)) (hcM s0 hs0)
  obtain ⟨w713276, w941848⟩ := Finset.mem_erase.mp hs
  exact M.mul_mem (hM s w941848 w713276) (hcM s w941848)

theorem w084180 (τ R : Type) [CommRing R] [Algebra R L] (F : Subfield L)
    (hF : ∀ y, y ∈ F ↔ ∃ r, algebraMap R L r = y) (μ : τ → L) (h : AlgebraicIndependent R μ) :
    AlgebraicIndependent F μ := by
  have := h.ringHom_of_comp_eq ((algebraMap R L).codRestrict F (fun r => (hF _).2 ⟨r, rfl⟩))
    (RingHom.id L) (fun y => by obtain ⟨r, hr⟩ := (hF y.1).1 y.2; exact ⟨r, Subtype.ext hr⟩)
    (fun a b hab => hab) (RingHom.ext fun r => rfl)
  exact this

theorem w897359.v908000 {σ' : Type} [Fintype σ'] (ρ : σ → σ') (hρ : ρ.Surjective) (π' : σ' → ι) (x' : σ' → Φ)
    (hx : ∀ i, ∃ s, π' s = i ∧ x' s ≠ 0) (h : w897359 j.toRingHom (π' ∘ ρ) (x' ∘ ρ) lam) : ∃ (L' : Type) (_ : Field L')
    (_ : Algebra κ L') (j' : Φ →ₐ[κ] L') (w952561 : σ' → L'), w897359 j'.toRingHom π' x' w952561 ∧
      Module.finrank (adjoin κ (Set.range w952561)) L' = Module.finrank (adjoin κ (Set.range lam)) L := by
  classical
  set t : σ' → σ := Function.surjInv hρ with w467053
  have ht : ∀ s', ρ (t s') = s' := Function.surjInv_eq hρ
  have w684869 : Function.Injective t := fun a b hab => by rw [← ht a, ← ht b, hab]
  choose b' hb' using hx
  have w092647 : Function.Injective b' := fun a b hab => by rw [← (hb' a).1, ← (hb' b).1, hab]
  let w271896 : σ' → L := fun s' => ∑ s with ρ s = s', lam s
  have w578680 : ∀ i, ∑ s' with π' s' = i, w271896 s' * j (x' s') = 0 := by
    intro i
    have key : ∀ s' ∈ (Finset.univ.filter fun s' => π' s' = i), w271896 s' * j (x' s') =
        ∑ s ∈ (Finset.univ.filter fun s => π' (ρ s) = i) with ρ s = s', lam s * j (x' (ρ s)) := by
      intro s' hs'
      simp only [w271896]
      rw [Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr ?_ (fun s hs => ?_)
      · ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
        constructor
        · intro e; exact ⟨by rw [e]; exact hs', e⟩
        · exact fun e => e.2
      · rw [(Finset.mem_filter.mp hs).2.2]
    have w423081 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => π' (ρ s) = i)
      (t := Finset.univ.filter fun s' => π' s' = i) (g := ρ) (fun s hs => by simpa using hs)
      (fun s => lam s * j (x' (ρ s)))
    have h2 : ∑ s ∈ Finset.univ.filter (fun s => π' (ρ s) = i), lam s * j (x' (ρ s)) = 0 := by
      simpa using h.rel i
    rw [Finset.sum_congr rfl key]
    refine Eq.trans ?_ h2
    convert w423081 using 3
  have w220706 : Fintype.card σ' ≤ Fintype.card σ := Fintype.card_le_of_injective t w684869
  have w179842 : Fintype.card ι ≤ Fintype.card σ' := Fintype.card_le_of_injective b' w092647
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg j.toRingHom.fieldRange L = n := by
    have h1 := h.trdeg
    have : Algebra.trdeg j.toRingHom.fieldRange L < Cardinal.aleph0 := by
      calc _ ≤ Algebra.trdeg j.toRingHom.fieldRange L + Fintype.card ι := le_self_add
        _ = Fintype.card σ := h1
        _ < _ := Cardinal.natCast_lt_aleph0
    exact Cardinal.lt_aleph0.mp this
  have hn' : n + Fintype.card ι = Fintype.card σ := by
    have h1 := h.trdeg
    rw [hn] at h1
    exact_mod_cast h1
  have hE : Fintype.card {s : σ // s ∉ Set.range t} = Fintype.card σ - Fintype.card σ' := by
    rw [Fintype.card_subtype_compl]
    congr 1
    convert Fintype.card_congr (Equiv.ofInjective t w684869).symm
  have hD : Fintype.card {s' : σ' // s' ∉ Set.range b'} = Fintype.card σ' - Fintype.card ι := by
    rw [Fintype.card_subtype_compl]
    congr 1
    convert Fintype.card_congr (Equiv.ofInjective b' w092647).symm
  have hle : Cardinal.mk ({s : σ // s ∉ Set.range t} ⊕ {s' : σ' // s' ∉ Set.range b'}) ≤
      Algebra.trdeg j.toRingHom.fieldRange L := by
    rw [hn, Cardinal.mk_fintype, Fintype.card_sum, hE, hD]
    exact_mod_cast (by omega : Fintype.card σ - Fintype.card σ' + (Fintype.card σ' - Fintype.card ι) ≤ n)
  have w219050 : ∀ M : Subfield L, (∀ a, j a ∈ M) → (∀ d : {s' : σ' // s' ∉ Set.range b'}, w271896 d.1 ∈ M) →
      ∀ s', w271896 s' ∈ M := by
    intro M hj hd s'
    by_cases hs : s' ∈ Set.range b'
    · obtain ⟨i, rfl⟩ := hs
      refine w384769 σ' L M (Finset.univ.filter fun s' => π' s' = i) (b' i) (by simp [(hb' i).1])
        w271896 (fun s' => j (x' s')) (by rw [Ne, map_eq_zero]; exact (hb' i).2) (w578680 i) (fun s hs w713276 => ?_)
        (fun s _ => hj _)
      refine hd ⟨s, ?_⟩
      rintro ⟨k, rfl⟩
      have : k = i := by simpa [(hb' k).1] using hs
      exact w713276 (by rw [this])
    · exact hd ⟨s', hs⟩
  have w816830 : ∀ M : Subfield L, (∀ s', w271896 s' ∈ M) → (∀ e : {s : σ // s ∉ Set.range t}, lam e.1 ∈ M) →
      ∀ s, lam s ∈ M := by
    intro M hM he s
    by_cases hs : s ∈ Set.range t
    · obtain ⟨s', rfl⟩ := hs
      have h1 : w271896 s' = lam (t s') + ∑ s ∈ (Finset.univ.filter fun s => ρ s = s').erase (t s'), lam s :=
        (Finset.add_sum_erase _ _ (by simp [ht])).symm
      have h2 : lam (t s') = w271896 s' - ∑ s ∈ (Finset.univ.filter fun s => ρ s = s').erase (t s'), lam s := by
        rw [h1]; ring
      rw [h2]
      refine M.sub_mem (hM s') (M.sum_mem fun s hs => he ⟨s, ?_⟩)
      rintro ⟨s'', rfl⟩
      obtain ⟨w713276, hs1⟩ := Finset.mem_erase.mp hs
      have : s'' = s' := by simpa [ht] using hs1
      exact w713276 (by rw [this])
    · exact he ⟨s, hs⟩
  let g : {s : σ // s ∉ Set.range t} ⊕ {s' : σ' // s' ∉ Set.range b'} → L :=
    Sum.elim (fun e => lam e.1) (fun d => w271896 d.1)
  have hgen : Subfield.closure (Set.range j ∪ Set.range g) = ⊤ := by
    set M := Subfield.closure (Set.range j ∪ Set.range g) with hM
    have hj : ∀ a, j a ∈ M := fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    have hl := w816830 M (w219050 M hj fun d => Subfield.subset_closure (Or.inr ⟨Sum.inr d, rfl⟩))
      fun e => Subfield.subset_closure (Or.inr ⟨Sum.inl e, rfl⟩)
    refine top_unique ?_
    rw [← h.gen, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · exact hj a
    · exact hl s
  have htop : IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have : y ∈ Subfield.closure (Set.range j ∪ Set.range g) := by rw [hgen]; trivial
    refine (Subfield.closure_le (t := (IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g)).toSubfield)).mpr
      ?_ this
    rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩)
    · exact IntermediateField.algebraMap_mem _ (⟨j a, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩ : j.toRingHom.fieldRange)
    · exact IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩
  have w067769 : Algebra.IsAlgebraic (IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g)) L := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g))
  have halg : Algebra.IsAlgebraic (Algebra.adjoin j.toRingHom.fieldRange (Set.range g)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp w067769
  have hbasis : IsTranscendenceBasis j.toRingHom.fieldRange g :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite _ g hle
  have hind := AlgebraicIndependent.sumElim_iff.mp hbasis.1
  let K : IntermediateField κ L := IntermediateField.adjoin κ (Set.range j ∪ Set.range w271896)
  have w706711 : ∀ a, j a ∈ K := fun a => IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, rfl⟩)
  have w194647 : ∀ s', w271896 s' ∈ K := fun s' => IntermediateField.subset_adjoin _ _ (Or.inr ⟨s', rfl⟩)
  let j' : Φ →ₐ[κ] K := j.codRestrict K.toSubalgebra w706711
  let w952561 : σ' → K := fun s' => ⟨w271896 s', w194647 s'⟩
  refine ⟨K, inferInstance, inferInstance, j', w952561, ?_, ?_⟩
  · rw [w140555 b' hb']
    refine ⟨fun i => ?_, ?_, ?_⟩
    · apply Subtype.val_injective
      have w776484 : ∀ a, ((j.codRestrict K.toSubalgebra w706711 a : K) : L) = j a := fun a => rfl
      simpa [w952561, j', w776484] using w578680 i
    · refine AlgebraicIndependent.of_ringHom_of_comp_eq
        ((K.val.toRingHom).restrict j'.toRingHom.fieldRange j.toRingHom.fieldRange ?_) K.val hind.1 ?_ ?_
      · intro y hy
        obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hy
        exact RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
      · intro a b hab
        have h1 := congrArg Subtype.val hab
        apply Subtype.ext
        apply Subtype.ext
        exact h1
      · exact RingHom.ext fun y => rfl
    · set N := Subfield.closure (Set.range j'.toRingHom ∪ Set.range fun d : {s' : σ' // s' ∉ Set.range b'} => w952561 d)
        with hN
      have hj' : ∀ a, j a ∈ N.map K.val.toRingHom :=
        fun a => Subfield.mem_map.mpr ⟨j' a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      have hd' : ∀ d : {s' : σ' // s' ∉ Set.range b'}, w271896 d.1 ∈ N.map K.val.toRingHom :=
        fun d => Subfield.mem_map.mpr ⟨w952561 d, Subfield.subset_closure (Or.inr ⟨d, rfl⟩), rfl⟩
      have w264725 := w219050 _ hj' hd'
      have w182131 : K.toSubfield ≤ N.map K.val.toRingHom := by
        show Subfield.closure (Set.range (algebraMap κ L) ∪ (Set.range j ∪ Set.range w271896)) ≤ _
        rw [Subfield.closure_le]
        rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩ | ⟨s', rfl⟩)
        · rw [← j.commutes c]; exact hj' _
        · exact hj' a
        · exact w264725 s'
      refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.mp (w182131 y.2)
      have : z = y := Subtype.ext hzy
      rwa [this] at hz
  · have hEF : (IntermediateField.adjoin κ (Set.range w271896)).toSubfield ≤ K.toSubfield := by
      intro y hy
      exact (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨s', rfl⟩; exact w194647 s') :
        IntermediateField.adjoin κ (Set.range w271896) ≤ K) hy
    set S := Set.range fun d : {s' : σ' // s' ∉ Set.range b'} => w271896 d.1 with hS
    have w825365 : ∀ y, y ∈ K.toSubfield ↔ ∃ r : IntermediateField.adjoin j.toRingHom.fieldRange S,
        algebraMap _ L r = y := by
      intro y
      constructor
      · intro hy
        have hle : K.toSubfield ≤ (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield := by
          have hj0 : ∀ a, j a ∈ (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield := fun a =>
            IntermediateField.algebraMap_mem _ (⟨j a, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩ : j.toRingHom.fieldRange)
          have w264725 := w219050 _ hj0 (fun d => IntermediateField.subset_adjoin _ _ ⟨d, rfl⟩)
          show Subfield.closure (Set.range (algebraMap κ L) ∪ (Set.range j ∪ Set.range w271896)) ≤ _
          rw [Subfield.closure_le]
          rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩ | ⟨s', rfl⟩)
          · rw [← j.commutes c]; exact hj0 _
          · exact hj0 a
          · exact w264725 s'
        exact ⟨⟨y, hle hy⟩, rfl⟩
      · rintro ⟨r, rfl⟩
        have hle : (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield ≤ K.toSubfield := by
          show Subfield.closure (Set.range (algebraMap j.toRingHom.fieldRange L) ∪ S) ≤ _
          rw [Subfield.closure_le]
          rintro _ (⟨c, rfl⟩ | ⟨d, rfl⟩)
          · obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp c.2
            show (c : L) ∈ K
            rw [← ha]; exact w706711 a
          · exact w194647 d.1
        exact hle r.2
    have hμ : AlgebraicIndependent K.toSubfield (fun e : {s : σ // s ∉ Set.range t} => lam e.1) :=
      w084180 _ _ K.toSubfield w825365 _ (IntermediateField.algebraicIndependent_adjoin_iff.mpr hind.2)
    have key := w106862 _ _ hEF _ hμ
    have w305456 : Subfield.closure ((K.toSubfield : Set L) ∪
        Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1) = ⊤ := by
      refine top_unique ?_
      rw [← h.gen, Subfield.closure_le]
      have hl := w816830 (Subfield.closure ((K.toSubfield : Set L) ∪
          Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1))
        (fun s' => Subfield.subset_closure (Or.inl (w194647 s'))) (fun e => Subfield.subset_closure (Or.inr ⟨e, rfl⟩))
      rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
      · exact Subfield.subset_closure (Or.inl (w706711 a))
      · exact hl s
    have w175702 : Subfield.closure (((IntermediateField.adjoin κ (Set.range w271896)).toSubfield : Set L) ∪
        Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1) = (IntermediateField.adjoin κ (Set.range lam)).toSubfield := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        have hle : IntermediateField.adjoin κ (Set.range w271896) ≤ IntermediateField.adjoin κ (Set.range lam) := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨s', rfl⟩
          exact sum_mem fun s _ => IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
        rintro _ (hy | ⟨e, rfl⟩)
        · exact hle hy
        · exact IntermediateField.subset_adjoin _ _ ⟨e.1, rfl⟩
      · show Subfield.closure (Set.range (algebraMap κ L) ∪ Set.range lam) ≤ _
        rw [Subfield.closure_le]
        have hl := w816830 (Subfield.closure (((IntermediateField.adjoin κ (Set.range w271896)).toSubfield : Set L) ∪
            Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1))
          (fun s' => Subfield.subset_closure (Or.inl (IntermediateField.subset_adjoin _ _ ⟨s', rfl⟩)))
          (fun e => Subfield.subset_closure (Or.inr ⟨e, rfl⟩))
        rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ c))
        · exact hl s
    rw [w305456, w175702] at key
    have e1 : Module.finrank (IntermediateField.adjoin κ (Set.range lam)) L =
        IntermediateField.relfinrank (IntermediateField.adjoin κ (Set.range w271896)) K := by
      rw [← IntermediateField.relfinrank_top_right]
      unfold IntermediateField.relfinrank
      rw [IntermediateField.top_toSubfield]
      exact key
    have w694113 : (IntermediateField.adjoin κ (Set.range w271896)).comap K.val =
        IntermediateField.adjoin κ (Set.range w952561) := by
      have : Set.range w271896 = K.val '' Set.range w952561 := by rw [← Set.range_comp]; rfl
      rw [this, ← IntermediateField.adjoin_map, IntermediateField.comap_map]
    rw [e1, ← w694113, IntermediateField.finrank_comap, IntermediateField.fieldRange_val]
def v954533 (l : List (Finset Φ)) (π : σ → Fin l.length) (x : σ → Φ) : Prop := ∀ i, x '' {s | π s = i} = l.get i
theorem w312989 {L1 L2 τ : Type} [Field L1] [Field L2] [Algebra κ L1] [Algebra κ L2]
    (w630743 : Φ →ₐ[κ] L1) (w367541 : Φ →ₐ[κ] L2) (w455129 : τ → L1) (w359744 : τ → L2) (e : L1 ≃+* L2)
    (hj : ∀ a, e (w630743 a) = w367541 a) (hl : ∀ s, e (w455129 s) = w359744 s) :
    Module.finrank (adjoin κ (Set.range w455129)) L1 = Module.finrank (adjoin κ (Set.range w359744)) L2 := by
  have hc : ∀ c : κ, e (algebraMap κ L1 c) = algebraMap κ L2 c := fun c => by
    rw [← w630743.commutes c, hj, w367541.commutes]
  let E : L1 ≃ₐ[κ] L2 := AlgEquiv.ofRingEquiv (f := e) hc
  have hm : (adjoin κ (Set.range w455129)).map (E : L1 →ₐ[κ] L2) = adjoin κ (Set.range w359744) := by
    rw [IntermediateField.adjoin_map]
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext s
    exact hl s
  let i := (IntermediateField.intermediateFieldMap E (adjoin κ (Set.range w455129))).trans
    (IntermediateField.equivOfEq hm)
  exact Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv E.toRingEquiv (by ext y; rfl)

theorem w123373 {π : σ → Fin l.length} (hl : ∀ c ∈ l, w089809 c) (ht : Algebra.trdeg κ Φ = l.length) (hx : v954533 l π x)
    (h : w897359 j.toRingHom π x lam) : w204350 κ l = Module.finrank (adjoin κ (Set.range lam)) L := by
  have hmem : ∀ s, x s ∈ l.get (π s) := fun s => by
    have := hx (π s)
    have h2 : x s ∈ x '' {t | π t = π s} := ⟨s, rfl, rfl⟩
    rw [this] at h2
    exact h2
  let ρ : σ → (Σ i : Fin l.length, l.get i) := fun s => ⟨π s, ⟨x s, hmem s⟩⟩
  have hρ : ρ.Surjective := by
    rintro ⟨i, ⟨y, hy⟩⟩
    have hy' : y ∈ x '' {t | π t = i} := by rw [hx i]; exact hy
    obtain ⟨s, hs, rfl⟩ := hy'
    subst hs
    exact ⟨s, rfl⟩
  have hnz : ∀ i : Fin l.length, ∃ s : (Σ i : Fin l.length, l.get i), s.1 = i ∧ (s.2 : Φ) ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := hl (l.get i) (List.get_mem l i)
    exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩
  obtain ⟨L', _, _, j', w952561, hs', hf'⟩ := w897359.v908000 (j := j) ρ hρ Sigma.fst (fun s => (s.2 : Φ)) hnz h
  have hS : {N | ∃ (L2 : Type) (_ : Field L2) (_ : Algebra κ L2) (w367541 : Φ →ₐ[κ] L2)
      (w359744 : (Σ i : Fin l.length, l.get i) → L2), w897359 w367541.toRingHom Sigma.fst (fun s => (s.2 : Φ)) w359744 ∧
        Module.finrank (adjoin κ (Set.range w359744)) L2 = N} = {Module.finrank (adjoin κ (Set.range lam)) L} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L2, _, _, w367541, w359744, w344415, rfl⟩
      obtain ⟨e, he1, w441559⟩ := w897359.v633342 hnz hs' w344415
      rw [← hf']
      exact (w312989 j' w367541 w952561 w359744 e he1 w441559).symm
    · rintro rfl
      exact ⟨L', inferInstance, inferInstance, j', w952561, hs', hf'⟩
  unfold w204350
  split_ifs with hc
  · rw [hS, csSup_singleton]
  · exact absurd ⟨ht, hl⟩ hc
theorem w191607 (g : Φ) (hg : g ≠ 0) (a : Finset Φ) : w089809 (a.image (g * ·)) ↔ w089809 a := by
  constructor
  · rintro ⟨y, hy, hy0⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx, fun h0 => hy0 (by rw [h0, mul_zero])⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨g * x, Finset.mem_image_of_mem _ hx, mul_ne_zero hg hx0⟩

theorem w141309 (l₁ l₂ : List (Finset Φ))
    (h : List.Forall₂ (fun a b => ∃ g : Φ, g ≠ 0 ∧ b = a.image (g * ·)) l₁ l₂) :
    (∀ c ∈ l₁, w089809 c) ↔ ∀ c ∈ l₂, w089809 c := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    obtain ⟨g, hg, rfl⟩ := hab
    simp only [List.forall_mem_cons]
    rw [ih, w191607 g hg]

theorem w579097 (h : List.Forall₂ (fun a b => ∃ g : Φ, g ≠ 0 ∧ b = a.image (g * ·)) l l') : w204350 κ l = w204350 κ l' := by
  have hlen : l.length = l'.length := h.length_eq
  have w512932 := w141309 l l' h
  by_cases hc : Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, w089809 c
  swap
  · have hc' : ¬ (Algebra.trdeg κ Φ = l'.length ∧ ∀ c ∈ l', w089809 c) := by rwa [← hlen, ← w512932]
    unfold w204350
    rw [ite_cond_eq_false _ _ (eq_false hc), ite_cond_eq_false _ _ (eq_false  hc')]
  obtain ⟨ht, hl⟩ := hc
  have hl' : ∀ c ∈ l', w089809 c := w512932.1 hl
  have ht' : Algebra.trdeg κ Φ = l'.length := by rw [ht, hlen]
  have hg : ∀ i : Fin l.length, ∃ g : Φ, g ≠ 0 ∧ l'.get (Fin.cast hlen i) = (l.get i).image (g * ·) := by
    intro i
    rw [List.forall₂_iff_get] at h
    exact h.2 i.1 i.2 (hlen ▸ i.2)
  choose g hg0 hgl using hg
  let x : (Σ i : Fin l.length, (l.get i)) → Φ := fun s => (s.2 : Φ)
  have w713276 : ∀ i, ∃ s : (Σ i : Fin l.length, (l.get i)), s.1 = i ∧ x s ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := hl _ (List.get_mem l i)
    exact ⟨⟨i, y, hy⟩, rfl, hy0⟩
  obtain ⟨L, _, _, j, lam, hs⟩ := w791933 (κ := κ) Sigma.fst x w713276
  have hL : v954533 l Sigma.fst x := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨i₁, y₁, hy₁⟩, hi, rfl⟩
      have hi' : i₁ = i := hi
      subst hi'
      exact hy₁
    · intro hy
      exact ⟨⟨i, y, hy⟩, rfl, rfl⟩
  rw [w123373 hl ht hL hs]
  let π' : (Σ i : Fin l.length, (l.get i)) → Fin l'.length := fun s => Fin.cast hlen s.1
  let x' : (Σ i : Fin l.length, (l.get i)) → Φ := fun s => g s.1 * s.2
  have hcast : ∀ (i₁ i : Fin l.length), Fin.cast hlen i₁ = Fin.cast hlen i → i₁ = i := by
    intro i₁ i e
    exact Fin.ext (by simpa using congrArg Fin.val e)
  have hsurj : ∀ i' : Fin l'.length, ∃ i : Fin l.length, Fin.cast hlen i = i' :=
    fun i' => ⟨Fin.cast hlen.symm i', by ext; simp⟩
  have hL' : v954533 l' π' x' := by
    intro i'
    obtain ⟨i, rfl⟩ := hsurj i'
    rw [hgl i, Finset.coe_image]
    ext y
    constructor
    · rintro ⟨⟨i₁, y₁, hy₁⟩, hi, rfl⟩
      have hi' : i₁ = i := hcast i₁ i hi
      subst hi'
      exact ⟨y₁, hy₁, rfl⟩
    · rintro ⟨y₁, hy₁, rfl⟩
      exact ⟨⟨i, y₁, hy₁⟩, rfl, rfl⟩
  have hs' : w897359 j.toRingHom π' x' lam := by
    refine ⟨fun i' => ?_, hs.gen, ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj i'
      have h0 := congrArg (j.toRingHom (g i) * ·) (hs.rel i)
      simp only [mul_zero, Finset.mul_sum] at h0
      rw [← h0]
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcast s.1 i, fun e => by simp only [π', e]⟩
      · intro s hs1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1
        have w344415 : s.1 = i := hs1
        simp only [x', x, w344415, map_mul]
        ring
    · have hc : Fintype.card (Fin l'.length) = Fintype.card (Fin l.length) := by simp [hlen]
      rw [hc]
      exact hs.trdeg
  rw [w123373 hl' ht' hL' hs']
variable [CharZero κ] [Algebra.EssFiniteType κ Φ]
theorem w373554 {R R' A A' : Type} [Field R] [Field R'] [Field A] [Field A']
    [Algebra R A] [Algebra R' A'] (f : R ≃+* R') (e : A ≃+* A')
    (h : (algebraMap R' A').comp f.toRingHom = e.toRingHom.comp (algebraMap R A)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i => ?_
  have hi : AlgebraicIndependent R' (e ∘ ((↑) : i.1 → A)) :=
    (algebraicIndependent_ringHom_iff_of_comp_eq f e e.injective h).2 i.2
  exact hi.cardinalMk_le_trdeg

theorem w015384 {R R' A A' : Type} [Field R] [Field R'] [Field A] [Field A']
    [Algebra R A] [Algebra R' A'] (f : R ≃+* R') (e : A ≃+* A')
    (h : (algebraMap R' A').comp f.toRingHom = e.toRingHom.comp (algebraMap R A)) :
    Algebra.trdeg R A = Algebra.trdeg R' A' := by
  refine le_antisymm (w373554 f e h) (w373554 f.symm e.symm ?_)
  ext r
  apply e.injective
  have := congrArg (fun φ => φ (f.symm r)) h
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at this
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  exact this.symm

theorem w998242 {M M2 : Type} [Field M] [Field M2] (g : M →+* M2) (E : Subfield M) :
    Algebra.trdeg (E.map g) M2 = Algebra.trdeg E M + Algebra.trdeg g.fieldRange M2 := by
  have hle : E.map g ≤ g.fieldRange := by
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  let _ : Algebra (E.map g) g.fieldRange := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (E.map g) g.fieldRange M2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← trdeg_add_eq (E.map g) g.fieldRange (A := M2)]
  congr 1
  symm
  let e : M ≃+* g.fieldRange := RingEquiv.ofBijective g.rangeRestrictField
    ⟨fun a b hab => g.injective (congrArg Subtype.val hab), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩
  let f : E ≃+* E.map g := RingEquiv.ofBijective ((g.comp E.subtype).codRestrict (E.map g).toSubring
      (fun a => ⟨a, a.2, rfl⟩))
    ⟨fun a b hab => Subtype.ext (g.injective (congrArg Subtype.val hab)),
      fun ⟨_, a, ha, rfl⟩ => ⟨⟨a, ha⟩, rfl⟩⟩
  exact w015384 f e (by ext; rfl)

theorem w995486 {A B M : Type} [Field A] [Field B] [Field M] [Algebra A M] [Algebra B M]
    (w459039 : IntermediateField A M) (w367924 : IntermediateField B M) (h : w459039.toSubfield = w367924.toSubfield) :
    Module.finrank w459039 M = Module.finrank w367924 M := by
  have e1 : Module.finrank w459039 M = Module.finrank w459039.toSubfield M := rfl
  have e2 : Module.finrank w367924 M = Module.finrank w367924.toSubfield M := rfl
  rw [e1, e2, h]

theorem w869794 {σ₁ σ₂ : Type} (l₁ l₂ : List (Finset Φ)) (π₁ : σ₁ → Fin l₁.length) (x₁ : σ₁ → Φ)
    (π₂ : σ₂ → Fin l₂.length) (x₂ : σ₂ → Φ) (h₁ : v954533 l₁ π₁ x₁) (h₂ : v954533 l₂ π₂ x₂) :
    v954533 (l₁ ++ l₂) (Sum.elim (fun s => Fin.cast (List.length_append).symm (Fin.castAdd l₂.length (π₁ s)))
      (fun s => Fin.cast (List.length_append).symm (Fin.natAdd l₁.length (π₂ s)))) (Sum.elim x₁ x₂) := by
  intro i
  obtain ⟨k, rfl⟩ : ∃ k : Fin (l₁.length + l₂.length), i = Fin.cast (List.length_append).symm k :=
    ⟨Fin.cast List.length_append i, by ext; simp⟩
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [show (l₁ ++ l₂).get (Fin.cast List.length_append.symm (Fin.castAdd l₂.length k)) = l₁.get k by
      simp [List.getElem_append_left], ← h₁ k]
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨s, hs, rfl⟩
      · omega
    · rintro ⟨s, hs, rfl⟩
      exact Or.inl ⟨s, hs, rfl⟩
  · rw [show (l₁ ++ l₂).get (Fin.cast List.length_append.symm (Fin.natAdd l₁.length k)) = l₂.get k by
      simp [List.getElem_append_right], ← h₂ k]
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · omega
      · exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact Or.inr ⟨s, by omega, rfl⟩

theorem w176935 {M : Type} [Field M] (f : Φ →+* M) (l : List (Finset Φ)) :
    v954533 l (fun s : (Σ i : Fin (l.map (Finset.image f)).length, (l.map (Finset.image f)).get i) => Fin.cast (List.length_map _) s.1)
      (fun s => Function.invFun f (s.2 : M)) := by
  intro i
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, y, hy⟩, hk, rfl⟩
    subst hk
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast, Finset.mem_image] at hy ⊢
    obtain ⟨b, hb, rfl⟩ := hy
    rw [Function.leftInverse_invFun f.injective b]
    exact hb
  · intro ha
    refine ⟨⟨Fin.cast (List.length_map _).symm i, f a, ?_⟩, ?_, ?_⟩
    · simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast, Finset.mem_image]
      exact ⟨a, ha, rfl⟩
    · ext; simp
    · exact Function.leftInverse_invFun f.injective a

theorem w121218 {π : σ → Fin l.length} (hl : ∀ c ∈ l, w089809 c) (hl' : ∀ c ∈ l', w089809 c) (hx : v954533 l π x)
    (ht : Algebra.trdeg κ Φ = (l'.length + l.length : ℕ)) (h : w897359 j.toRingHom π x lam) :
    w204350 κ (l' ++ l) = w204350 (adjoin κ (Set.range lam)) (l'.map (Finset.image j)) := by
  set K := adjoin κ (Set.range lam) with w423438
  set l'' : List (Finset L) := l'.map (Finset.image j) with w702387
  have hlen : l''.length = l'.length := List.length_map _
  have w033420 : ∀ c ∈ l'', w089809 c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, hy, hy0⟩ := hl' a ha
    exact ⟨j y, Finset.mem_image_of_mem _ hy, (map_ne_zero j).2 hy0⟩
  have hex : ∀ i : Fin l''.length, ∃ s : (Σ i : Fin l''.length, l''.get i), s.1 = i ∧ (s.2 : L) ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := w033420 _ (List.get_mem _ _)
    exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩
  obtain ⟨L2, _, _, w367541, w952561, h'⟩ := w791933 (κ := K) (Φ := L) (σ := Σ i : Fin l''.length, l''.get i)
      (Sigma.fst) (fun s => (s.2 : L)) hex
  letI : Algebra κ L2 := ((algebraMap K L2).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K L2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set J : Φ →ₐ[κ] L2 := (w367541.restrictScalars κ).comp j with w094489
  have w513829 : ∀ a, J a = w367541 (j a) := fun _ => rfl
  set w945614 : (Σ i : Fin l''.length, l''.get i) ⊕ σ → Fin (l' ++ l).length :=
    Sum.elim (fun s => Fin.cast (List.length_append).symm (Fin.castAdd l.length (Fin.cast hlen s.1)))
      (fun s => Fin.cast (List.length_append).symm (Fin.natAdd l'.length (π s))) with w412722
  set x'' : (Σ i : Fin l''.length, l''.get i) ⊕ σ → Φ :=
    Sum.elim (fun s => Function.invFun j (s.2 : L)) x with hx''
  set w951795 : (Σ i : Fin l''.length, l''.get i) ⊕ σ → L2 := Sum.elim w952561 (fun s => w367541 (lam s)) with w937913
  have w613110 : v954533 (l' ++ l) w945614 x'' :=
    w869794 l' l _ _ π x (w176935 j.toRingHom l') hx
  have hinv : ∀ s : (Σ i : Fin l''.length, l''.get i), j (Function.invFun j (s.2 : L)) = s.2 := by
    intro s
    apply Function.invFun_eq
    have hy := s.2.2
    simp only [l'', List.get_eq_getElem, List.getElem_map, Finset.mem_image] at hy
    obtain ⟨b, -, hb⟩ := hy
    exact ⟨b, hb⟩
  have w264725 : ∀ c ∈ l' ++ l, w089809 c := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hl' c hc
    · exact hl c hc
  have w871936 : w897359 J.toRingHom w945614 x'' w951795 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨k, rfl⟩ : ∃ k : Fin (l'.length + l.length), i = Fin.cast (List.length_append).symm k :=
        ⟨Fin.cast List.length_append i, by ext; simp⟩
      rw [Finset.sum_filter, Fintype.sum_sum_type]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · have e := h'.rel (Fin.cast hlen.symm k)
        rw [Finset.sum_filter] at e
        rw [Finset.sum_eq_zero (fun (s : σ) _ => ?_), add_zero]
        · refine Eq.trans ?_ e
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hc : (w945614 (Sum.inl s) = Fin.cast List.length_append.symm (Fin.castAdd l.length k)) ↔
              s.1 = Fin.cast hlen.symm k := by
            simp [w412722, Fin.ext_iff]
          by_cases hs : s.1 = Fin.cast hlen.symm k
          · rw [if_pos (hc.2 hs), if_pos hs]
            simp [w937913, hx'', w513829, hinv]
          · rw [if_neg (fun h => hs (hc.1 h)), if_neg hs]
        · rw [if_neg]
          intro hs
          simp [w412722, Fin.ext_iff] at hs
          omega
      · have e := h.rel k
        rw [Finset.sum_filter] at e
        rw [Finset.sum_eq_zero (fun (s : (Σ i : Fin l''.length, l''.get i)) _ => ?_), zero_add]
        · have e2 := congrArg w367541 e
          rw [map_zero, map_sum] at e2
          refine Eq.trans ?_ e2
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hc : (w945614 (Sum.inr s) = Fin.cast List.length_append.symm (Fin.natAdd l'.length k)) ↔
              π s = k := by
            simp [w412722, Fin.ext_iff]
          by_cases hs : π s = k
          · rw [if_pos (hc.2 hs), if_pos hs]
            simp [w937913, hx'', w513829]
          · rw [if_neg (fun h => hs (hc.1 h)), if_neg hs, map_zero]
        · rw [if_neg]
          intro hs
          simp [w412722, Fin.ext_iff] at hs
          omega
    · have hT : ∀ y : L, w367541 y ∈ Subfield.closure (Set.range J.toRingHom ∪ Set.range w951795) := by
        have htop : Subfield.closure (Set.range j.toRingHom ∪ Set.range lam) ≤
            (Subfield.closure (Set.range J.toRingHom ∪ Set.range w951795)).comap w367541.toRingHom := by
          rw [Subfield.closure_le]
          rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
          · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
          · exact Subfield.subset_closure (Or.inr ⟨Sum.inr s, rfl⟩)
        rw [h.gen] at htop
        intro y
        exact htop (Subfield.mem_top y)
      rw [eq_top_iff, ← h'.gen, Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨s, rfl⟩)
      · exact hT y
      · exact Subfield.subset_closure (Or.inr ⟨Sum.inl s, rfl⟩)
    · have hF0 : J.toRingHom.fieldRange = (j.toRingHom.fieldRange).map w367541.toRingHom := by
        rw [RingHom.map_fieldRange]
        rfl
      rw [hF0, w998242, Fintype.card_sum, Nat.cast_add, ← h.trdeg, ← h'.trdeg]
      simp only [Fintype.card_fin, List.length_append, hlen, Nat.cast_add]
      ring
  have hL := w123373 (κ := κ) (L := L2) (j := J) (l := l' ++ l) (π := w945614) (x := x'') (lam := w951795) w264725
    (by rw [ht, List.length_append, Nat.cast_add]) w613110 w871936
  have hF : (adjoin κ (Set.range w951795)).toSubfield = (adjoin K (Set.range w952561)).toSubfield := by
    apply le_antisymm
    · intro z hz
      have hle : adjoin κ (Set.range w951795) ≤ (adjoin K (Set.range w952561)).restrictScalars κ := by
        rw [adjoin_le_iff]
        rintro _ ⟨s | s, rfl⟩
        · exact subset_adjoin K _ ⟨s, rfl⟩
        · show w367541 (lam s) ∈ adjoin K (Set.range w952561)
          have h1 : w367541 (lam s) = algebraMap K L2 ⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩ := by
            rw [← w367541.commutes]; rfl
          rw [h1]
          exact (adjoin K (Set.range w952561)).algebraMap_mem _
      exact hle hz
    · rw [adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
      · have hK' : K ≤ (adjoin κ (Set.range w951795)).comap (w367541.restrictScalars κ) := by
          rw [adjoin_le_iff]
          rintro _ ⟨s, rfl⟩
          exact subset_adjoin κ _ ⟨Sum.inr s, rfl⟩
        have hc : w367541 (c : L) ∈ adjoin κ (Set.range w951795) := hK' c.2
        have h2 : algebraMap K L2 c = w367541 (c : L) := (w367541.commutes c).symm
        rw [h2]
        exact hc
      · exact subset_adjoin κ _ ⟨Sum.inl s, rfl⟩
  rw [hL, w995486 _ _ hF]
  by_cases hK : Algebra.trdeg K L = l''.length
  · exact (w123373 (κ := K) (Φ := L) (L := L2) (j := w367541) (l := l'') (π := Sigma.fst) (x := fun s => (s.2 : L))
      (lam := w952561) w033420 hK (fun i => by ext a; simp) h').symm
  · rw [w204350, ite_eq_right_of_eq_false _ _ (eq_false (fun hc => hK hc.1)), ← w995486 _ _ hF]
    by_contra w713276
    have : FiniteDimensional (adjoin κ (Set.range w951795)) L2 :=
      Module.finite_of_finrank_pos (Nat.pos_of_ne_zero w713276)
    have h0 : Algebra.trdeg (adjoin κ (Set.range w951795)) L2 = 0 := trdeg_eq_zero_iff.2 inferInstance
    have hind : AlgebraicIndependent κ w951795 := by
      refine ((w897359.w129178 w871936).2.2).2 ?_
      rw [h0, zero_add, ht, Fintype.card_fin, List.length_append]
    have w336288 : AlgebraicIndependent κ lam := by
      have h4 : AlgebraicIndependent κ ((w367541.restrictScalars κ) ∘ lam) := hind.comp Sum.inr Sum.inr_injective
      exact AlgebraicIndependent.of_comp (w367541.restrictScalars κ) h4
    have h3 := ((w897359.w129178 h).2.2).1 w336288
    rw [Fintype.card_fin, ht, Nat.cast_add] at h3
    exact hK (by rw [hlen]; exact (Cardinal.add_nat_inj _).1 h3)
theorem w381299 (v : w877358 κ Φ) (u : Φ) (hu : IsAlgebraic κ u) : 0 ≤ v.v121985 u := by
  by_contra hneg
  push Not at hneg
  have hint : IsIntegral κ u := hu.isIntegral
  set p := minpoly κ u with hp
  have w295639 : p.Monic := minpoly.monic hint
  have hn : 0 < p.natDegree := minpoly.natDegree_pos hint
  have h0 : Polynomial.aeval u p = 0 := minpoly.aeval κ u
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, w295639.coeff_natDegree, one_smul] at h0
  have w916552 : u ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • u ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  have w112245 : v.w961495 (u ^ p.natDegree) (((p.natDegree - 1 : ℕ) : ℤ) * v.v121985 u) := by
    rw [w916552]
    refine w877358.w961495.v480196 (w877358.w961495.v078602 fun i hi => ?_)
    have hi' : i ≤ p.natDegree - 1 := by
      have := Finset.mem_range.1 hi; omega
    refine w877358.w961495.mono (((v.w271392 u).pow i).smul (p.coeff i)) ?_
    have : ((i : ℕ) : ℤ) ≤ ((p.natDegree - 1 : ℕ) : ℤ) := by exact_mod_cast hi'
    nlinarith
  have hu0 : u ≠ 0 := by
    rintro rfl; simp at hneg
  rw [v.v364476 (pow_ne_zero _ hu0), w877358.v182947] at w112245
  have : ((p.natDegree - 1 : ℕ) : ℤ) = (p.natDegree : ℤ) - 1 := by omega
  rw [this] at w112245
  nlinarith

theorem w500034 (ht : Algebra.trdeg κ Φ = 1) (u : Φ) (hu : IsAlgebraic κ u) : v957260 κ u = 0 := by
  unfold v957260
  apply Module.finrank_of_not_finite
  intro hfin
  have h1 : Algebra.IsAlgebraic κ κ⟮u⟯ := IntermediateField.isAlgebraic_adjoin_simple hu.isIntegral
  have h2 : Algebra.IsAlgebraic κ⟮u⟯ Φ := Algebra.IsAlgebraic.of_finite κ⟮u⟯ Φ
  have h3 : Algebra.IsAlgebraic κ Φ := Algebra.IsAlgebraic.trans κ κ⟮u⟯ Φ
  rw [_root_.trdeg_eq_zero] at ht
  exact zero_ne_one ht

theorem w688055 (ht : Algebra.trdeg κ Φ = 1) (u : Φ) (hu : Transcendental κ u) :
    FiniteDimensional κ⟮u⟯ Φ := by
  have hx : AlgebraicIndependent κ (fun _ : Unit => u) := algebraicIndependent_unique_type_iff.mpr hu
  have hB : IsTranscendenceBasis κ (fun _ : Unit => u) :=
    hx.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [ht]; simp)
  have alg := hB.isAlgebraic_field
  have hr : Set.range (fun _ : Unit => u) = {u} := Set.range_const
  rw [hr] at alg
  have : Algebra.EssFiniteType κ⟮u⟯ Φ := Algebra.EssFiniteType.of_comp κ κ⟮u⟯ Φ
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem w884288 (w : w877358 κ Φ) (y : Φ) (hy : w.v121985 y < 0) (p : Polynomial κ) (hp : p ≠ 0) :
    w.v121985 (Polynomial.aeval y p) = p.natDegree * w.v121985 y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hsum : Polynomial.aeval y p = (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) +
      p.coeff p.natDegree • y ^ p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have ha : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have w846707 : p.coeff p.natDegree • y ^ p.natDegree ≠ 0 := smul_ne_zero ha (pow_ne_zero _ hy0)
  have hto : w.v121985 (p.coeff p.natDegree • y ^ p.natDegree) = p.natDegree * w.v121985 y := by
    rw [Algebra.smul_def, w.v232594 ((map_ne_zero _).mpr ha) (pow_ne_zero _ hy0), w.w621130, w.v182947]
    ring
  have hr : w.w961495 (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) (p.natDegree * w.v121985 y + 1) := by
    apply w877358.w961495.v078602
    intro i hi
    apply w877358.w961495.smul
    rw [w.v364476 (pow_ne_zero _ hy0), w.v182947]
    have h1 : (i : ℤ) + 1 ≤ p.natDegree := by
      have := Finset.mem_range.1 hi
      omega
    nlinarith
  rw [hsum]
  have w713276 : ¬ w.w961495 ((∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree)
      (p.natDegree * w.v121985 y + 1) := by
    intro h
    have h2 := h.v121055 hr
    rw [add_sub_cancel_left, w.v364476 w846707, hto] at h2
    omega
  have w112245 : w.w961495 ((∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree)
      (p.natDegree * w.v121985 y) := (hr.mono (by omega)).add ((w.v364476 w846707).2 hto.ge)
  have w877074 : (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree ≠ 0 := by
    intro h
    apply w713276
    rw [h]
    exact w.w874764 _
  rw [w.v364476 w877074] at w112245 w713276
  omega

theorem w711668 (u : Φ) (hu : Transcendental κ u) (v : w877358 κ (RatFunc κ))
    (w573381 : v.val = RatFunc.inftyValuation κ) (w : w877358 κ Φ) (e : ℕ) (he : w.v121985 u = -e) (he0 : 0 < e) :
    w070328 ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom) w v e := by
  refine ⟨he0, fun g => ?_⟩
  by_cases hg : g = 0
  · subst hg
    simp
  have w173606 : v.v121985 g = -g.intDegree := by
    simp [w877358.v121985, w573381, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero (F := κ) hg]
  have hφ : ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom) g =
      Polynomial.aeval u g.num / Polynomial.aeval u g.denom := by
    simp [RatFunc.algEquivOfTranscendental_apply]
  have hnz : ∀ q : Polynomial κ, q ≠ 0 → Polynomial.aeval u q ≠ 0 := fun q hq h => hu ⟨q, hq, h⟩
  have hn : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hu0 : w.v121985 u < 0 := by omega
  rw [hφ, w.w620740 (hnz _ hn) (hnz _ hd), w884288 w u hu0 _ hn,
    w884288 w u hu0 _ hd, w173606, he]
  unfold RatFunc.intDegree
  ring

theorem w600515 : ∃ v : w877358 κ (RatFunc κ), v.val = RatFunc.inftyValuation κ := by
  refine ⟨⟨RatFunc.inftyValuation κ, ?_, ?_⟩, rfl⟩
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]⟩
    · refine ⟨RatFunc.X ^ (WithZero.log y), ?_⟩
      rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log hy]
  · intro c hc
    rw [RatFunc.algebraMap_eq_C]
    exact RatFunc.inftyValuation.C κ hc

theorem w197964 (v : w877358 κ (RatFunc κ)) (w573381 : v.val = RatFunc.inftyValuation κ) (a : v949032 v) :
    ∃ c : κ, algebraMap κ (v949032 v) c = a := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := IsLocalRing.residue_surjective a
  have hg' : v.val g ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hg
  have w724196 : ∀ p : Polynomial κ, p ≠ 0 →
      v.val (algebraMap (Polynomial κ) (RatFunc κ) p) = WithZero.exp (p.natDegree : ℤ) := by
    intro p hp
    rw [w573381, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial κ hp]
  set n := g.num
  set d := g.denom
  have hd : d ≠ 0 := RatFunc.denom_ne_zero g
  have w827377 : g = algebraMap (Polynomial κ) (RatFunc κ) n / algebraMap (Polynomial κ) (RatFunc κ) d :=
    (RatFunc.num_div_denom g).symm
  have w994962 : algebraMap (Polynomial κ) (RatFunc κ) d ≠ 0 := by
    simpa using hd
  let c : κ := if n.natDegree = d.natDegree then n.leadingCoeff / d.leadingCoeff else 0
  have hnd : n ≠ 0 → n.natDegree ≤ d.natDegree := by
    intro hn
    have h1 := hg'
    rw [w827377, map_div₀, w724196 n hn, w724196 d hd, ← WithZero.exp_sub, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at h1
    omega
  have hlt : n - Polynomial.C c * d = 0 ∨ (n - Polynomial.C c * d).natDegree < d.natDegree := by
    by_cases hn : n = 0
    · left
      have hc : c = 0 := by
        simp only [c]
        split_ifs <;> simp [hn]
      simp [hn, hc]
    by_cases w795580 : n.natDegree = d.natDegree
    · have hc : c = n.leadingCoeff / d.leadingCoeff := by simp [c, w795580]
      by_cases h0 : n - Polynomial.C c * d = 0
      · exact Or.inl h0
      right
      have w076920 : c ≠ 0 := by
        rw [hc]
        exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hn) (Polynomial.leadingCoeff_ne_zero.2 hd)
      have w529655 : n.degree = (Polynomial.C c * d).degree := by
        rw [Polynomial.degree_C_mul w076920, Polynomial.degree_eq_natDegree hn, Polynomial.degree_eq_natDegree hd, w795580]
      have hlc : n.leadingCoeff = (Polynomial.C c * d).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hc,
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 hd)]
      have := Polynomial.degree_sub_lt_left w529655 hn hlc
      rw [← w795580]
      exact Polynomial.natDegree_lt_natDegree h0 this
    · have hc : c = 0 := by simp [c, w795580]
      right
      rw [hc, map_zero, zero_mul, sub_zero]
      exact lt_of_le_of_ne (hnd hn) w795580
  refine ⟨c, ?_⟩
  have hsub : g - algebraMap κ (RatFunc κ) c =
      algebraMap (Polynomial κ) (RatFunc κ) (n - Polynomial.C c * d) / algebraMap (Polynomial κ) (RatFunc κ) d := by
    rw [w827377, map_sub, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    field_simp
  have w107972 : v.val (g - algebraMap κ (RatFunc κ) c) < 1 := by
    rw [hsub]
    rcases hlt with h0 | h0
    · rw [h0, map_zero, zero_div, map_zero]
      exact zero_lt_one
    · by_cases w713276 : n - Polynomial.C c * d = 0
      · rw [w713276, map_zero, zero_div, map_zero]
        exact zero_lt_one
      rw [map_div₀, w724196 _ w713276, w724196 d hd, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
  symm
  show IsLocalRing.residue (w770264 v) ⟨g, hg⟩ = IsLocalRing.residue (w770264 v) ⟨algebraMap κ (RatFunc κ) c, w509576 v c⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hE := Valuation.isEquiv_valuation_valuationSubring v.val
  refine lt_of_not_ge fun h => ?_
  have h2 := (hE 1 (g - algebraMap κ (RatFunc κ) c)).2 (by simpa using h)
  rw [map_one] at h2
  exact absurd w107972 (not_lt.2 h2)

theorem w196703 (u : Φ) (hu : Transcendental κ u) :
    ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom).fieldRange = κ⟮u⟯ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((RatFunc.algEquivOfTranscendental u hu) y).2
  · intro hx
    refine ⟨(RatFunc.algEquivOfTranscendental u hu).symm ⟨x, hx⟩, ?_⟩
    simp

theorem w822350 {K M : Type} [Field K] [Field M] [Algebra κ K] [Algebra κ M] (ψ : K →ₐ[κ] M)
    (hK : ∀ a : K, ∃ c : κ, algebraMap κ K c = a) : v857391 ψ = Module.finrank κ M := by
  have h : ψ.fieldRange = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro x ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := hK y
    change ψ (algebraMap κ K c) ∈ (⊥ : IntermediateField κ M)
    rw [AlgHom.commutes]
    exact IntermediateField.algebraMap_mem _ c
  unfold v857391
  rw [h, IntermediateField.finrank_bot']

theorem w927641 (ht : Algebra.trdeg κ Φ = 1) (u : Φ) : {v : w877358 κ Φ | v.v121985 u < 0}.Finite ∧
    (v957260 κ u : ℤ) = ∑ᶠ v : w877358 κ Φ, (Module.finrank κ (v949032 v) : ℤ) * max 0 (-v.v121985 u) := by
  by_cases hu : IsAlgebraic κ u
  · have h0 : ∀ v : w877358 κ Φ, 0 ≤ v.v121985 u := fun v => w381299 v u hu
    refine ⟨?_, ?_⟩
    · convert Set.finite_empty
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact h0 v
    · rw [w500034 ht u hu]
      have h1 : ∀ v : w877358 κ Φ, (Module.finrank κ (v949032 v) : ℤ) * max 0 (-v.v121985 u) = 0 := by
        intro v
        have := h0 v
        rw [max_eq_left (by omega)]
        simp
      simp [h1]
  · have hT : Transcendental κ u := hu
    set φ := (IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hT).toAlgHom with w121837
    have hfin := w688055 ht u hT
    have hrange := w196703 u hT
    have hrk : v857391 φ = v957260 κ u := by
      unfold v857391 v957260
      rw [hrange]
    have hpos : 0 < v857391 φ := by
      rw [hrk]
      unfold v957260
      exact Module.finrank_pos
    have : CharZero Φ := charZero_of_injective_algebraMap (algebraMap κ Φ).injective
    have : FiniteDimensional φ.fieldRange Φ := hrange ▸ hfin
    have : Algebra.IsSeparable φ.fieldRange Φ := inferInstance
    obtain ⟨v, w573381⟩ := w600515 (κ := κ)
    obtain ⟨s, e, f, hs, hf, -, hsum⟩ := w794760 φ hpos v
    have w992246 : v.v121985 RatFunc.X = -1 := by
      simp [w877358.v121985, w573381, RatFunc.inftyValuation.X]
    have w249483 : φ RatFunc.X = u := by
      simp [w121837]
    have key : ∀ w ∈ s, w.v121985 u = -(e w) := by
      intro w hw
      have hl : w070328 φ w v (e w) := (hs w (e w)).2 ⟨hw, rfl⟩
      have := hl.2 RatFunc.X
      rw [w249483, w992246] at this
      simpa using this
    have w362322 : ∀ w : w877358 κ Φ, w.v121985 u < 0 → w ∈ s := by
      intro w hw
      have hl := w711668 u hT v w573381 w (-w.v121985 u).toNat (by omega) (by omega)
      exact ((hs w _).1 hl).1
    have hres : ∀ w ∈ s, (Module.finrank κ (v949032 w) : ℤ) = f w := by
      intro w hw
      have hl : w070328 φ w v (e w) := (hs w (e w)).2 ⟨hw, rfl⟩
      obtain ⟨ψ, hψ⟩ := w802534 φ hl
      rw [← hf w hw ψ hψ, w822350 ψ (w197964 v w573381)]
    refine ⟨s.finite_toSet.subset fun w hw => w362322 w hw, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
    · rw [← hrk, ← hsum]
      push_cast
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hres w hw, key w hw]
      simp only [neg_neg]
      rw [max_eq_right (by positivity)]
      ring
    · intro w hw
      rw [Function.mem_support] at hw
      by_contra hws
      have : 0 ≤ w.v121985 u := by
        by_contra h
        exact hws (w362322 w (by omega))
      apply hw
      rw [max_eq_left (by omega)]
      simp
def w700652 (K : IntermediateField κ L) (w : w877358 K L) : w877358 κ L where
  val := w.val
  surj := w.surj
  const c hc := by
    have h := w.const (algebraMap κ K c) (by simpa using hc)
    rwa [← IsScalarTower.algebraMap_apply κ K L] at h

def w741052 (K : IntermediateField κ L) (w : w877358 κ L) (h : ∀ c : K, c ≠ 0 → w.val (c : L) = 1) :
    w877358 K L where
  val := w.val
  surj := w.surj
  const c hc := h c hc

theorem w516694 {k F : Type} [Field k] [Field F] [Algebra k F] (v v' : w877358 k F)
    (h : ∀ a, v.v121985 a = v'.v121985 a) : v = v' := by
  apply w877358.ext
  ext u
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.v994837 hu, v'.v994837 hu, h]

theorem w248157 (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (h : AlgebraicIndependent φ.toRingHom.fieldRange μ) : AlgebraicIndependent φ.fieldRange μ := h

theorem w517760 (g : Φ) : v957260 κ g⁻¹ = v957260 κ g := by
  unfold v957260
  have e : κ⟮g⁻¹⟯ = κ⟮g⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self κ g)
    · rw [adjoin_simple_le_iff]
      have := inv_mem (mem_adjoin_simple_self κ g⁻¹)
      rwa [inv_inv] at this
  rw [e]

theorem w694682 (ht : Algebra.trdeg κ Φ = 1) {g : Φ} (hg : g ≠ 0) :
    {v : w877358 κ Φ | v.v121985 g ≠ 0}.Finite ∧ ∑ᶠ v : w877358 κ Φ, (Module.finrank κ (v949032 v) : ℤ) * v.v121985 g = 0 := by
  obtain ⟨h1, e1⟩ := w927641 ht g
  obtain ⟨h2, e2⟩ := w927641 ht g⁻¹
  simp only [w877358.w926864, neg_neg] at h2 e2
  rw [w517760] at e2
  have hfin : {v : w877358 κ Φ | v.v121985 g ≠ 0} = {v | v.v121985 g < 0} ∪ {v | -v.v121985 g < 0} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  refine ⟨hfin ▸ h1.union h2, ?_⟩
  have hs1 : (Function.support fun v : w877358 κ Φ => (Module.finrank κ (v949032 v) : ℤ) * max 0 (-v.v121985 g)).Finite :=
    h1.subset fun v w573381 => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at w573381 ⊢
      by_contra hc; apply w573381; rw [max_eq_left (by omega)]; simp
  have w344415 : (Function.support fun v : w877358 κ Φ => (Module.finrank κ (v949032 v) : ℤ) * max 0 (v.v121985 g)).Finite :=
    h2.subset fun v w573381 => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at w573381 ⊢
      by_contra hc; apply w573381; rw [max_eq_left (by omega)]; simp
  have key : (fun v : w877358 κ Φ => (Module.finrank κ (v949032 v) : ℤ) * v.v121985 g) = fun v =>
      (Module.finrank κ (v949032 v) : ℤ) * max 0 (v.v121985 g) - (Module.finrank κ (v949032 v) : ℤ) * max 0 (-v.v121985 g) := by
    funext v; rw [← mul_sub]; congr 1; omega
  rw [key, finsum_sub_distrib w344415 hs1, ← e1, ← e2, sub_self]

theorem w628137 (K : IntermediateField κ L) : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap κ K).injective

theorem w143390 {τ : Type} (μ : τ → L) (u : L) :
    v957260 (adjoin κ (Set.range μ)) u = Module.finrank (adjoin κ (insert u (Set.range μ))) L := by
  unfold v957260
  have e : (IntermediateField.adjoin (adjoin κ (Set.range μ)) ({u} : Set L)).restrictScalars κ =
      adjoin κ (insert u (Set.range μ)) := by
    rw [adjoin_adjoin_left, Set.union_singleton]
  rw [← e]
  rfl

open scoped algebraAdjoinAdjoin in
theorem w273404 {k E τ : Type} [Field k] [Field E] [Algebra k E] [Fintype τ] (y : τ → E)
    (hy : AlgebraicIndependent k y) : Algebra.trdeg k (adjoin k (Set.range y)) = Fintype.card τ := by
  set A := Algebra.adjoin k (Set.range y)
  have hK : Algebra.trdeg k (adjoin k (Set.range y)) = Algebra.trdeg k A := by
    rw [← trdeg_add_eq k A, trdeg_eq_zero (R := A), add_zero]
  let y' : τ → A := fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range y') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, ha⟩ -
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x z hx hz ihx ihz => exact Subalgebra.add_mem _ ihx ihz
    | mul x z hx hz ihx ihz => exact Subalgebra.mul_mem _ ihx ihz
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y')) A := ⟨fun a => by
    have h := isAlgebraic_algebraMap (R := Algebra.adjoin k (Set.range y')) (A := A)
      (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin k (Set.range y'))
    exact h⟩
  have hle : Algebra.trdeg k A ≤ Fintype.card τ := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range y')).trans ?_
    rw [← Cardinal.mk_fintype]
    exact Cardinal.mk_range_le
  rw [hK]
  refine le_antisymm hle ?_
  have h' : AlgebraicIndependent k y' := AlgebraicIndependent.of_comp A.val hy
  rw [← Cardinal.mk_fintype]
  exact h'.cardinalMk_le_trdeg

theorem w281125 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤) :
    Algebra.trdeg (adjoin κ (Set.range μ)) L = 1 := by
  set F := φ.fieldRange
  have hE : Algebra.trdeg κ Φ = Algebra.trdeg κ F :=
    (AlgEquiv.ofInjectiveField φ).trdeg_eq.trans (by rw [← AlgHom.fieldRange_toSubalgebra]; rfl)
  have w406352 : adjoin F (Set.range μ) = ⊤ := by
    rw [eq_top_iff]
    have h1 : Set.range φ ⊆ adjoin F (Set.range μ) := by
      rintro _ ⟨a, rfl⟩
      exact (adjoin F (Set.range μ)).algebraMap_mem ⟨φ a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩⟩
    have h3 : Set.range μ ⊆ adjoin F (Set.range μ) := subset_adjoin _ _
    intro z _
    have hz : z ∈ Subfield.closure (Set.range φ ∪ Set.range μ) := by rw [hgen]; trivial
    exact (Subfield.closure_le (t := (adjoin F (Set.range μ)).toSubfield)).2 (Set.union_subset h1 h3) hz
  have w204204 : Algebra.trdeg F L = Fintype.card τ := by
    rw [← w273404 μ hμ, w406352]
    exact (IntermediateField.topEquiv (F := F) (E := L)).trdeg_eq.symm
  have hL : Algebra.trdeg κ L = 1 + Fintype.card τ := by
    rw [← trdeg_add_eq κ F, ← hE, ht, w204204]
  have hK : Algebra.trdeg κ (adjoin κ (Set.range μ)) = Fintype.card τ :=
    w273404 μ (hμ.restrictScalars (K := F) (by exact (algebraMap κ F).injective))
  have w081924 := trdeg_add_eq κ (adjoin κ (Set.range μ)) (A := L)
  rw [hK, hL] at w081924
  have hfin : Algebra.trdeg (adjoin κ (Set.range μ)) L < Cardinal.aleph0 :=
    (le_add_self.trans_eq w081924).trans_lt (by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 hfin
  rw [hb] at w081924 ⊢
  norm_cast at w081924 ⊢
  omega

theorem w950548 (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L)
    (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤) :
    Algebra.EssFiniteType (adjoin κ (Set.range μ)) L := by
  have w494919 : Algebra.EssFiniteType κ L := by
    obtain ⟨s, hs⟩ := fg_top κ Φ
    rw [← fg_top_iff]
    refine fg_def.2 ⟨φ '' s ∪ Set.range μ, (s.finite_toSet.image _).union (Set.finite_range _), ?_⟩
    rw [eq_top_iff]
    have h1 : Set.range φ ⊆ adjoin κ (φ '' s ∪ Set.range μ) := by
      rintro _ ⟨a, rfl⟩
      have ha : φ a ∈ (adjoin κ (s : Set Φ)).map φ := ⟨a, by rw [hs]; trivial, rfl⟩
      rw [adjoin_map] at ha
      exact adjoin.mono _ _ _ Set.subset_union_left ha
    have h3 : Set.range μ ⊆ adjoin κ (φ '' s ∪ Set.range μ) := fun z hz => subset_adjoin _ _ (Or.inr hz)
    intro z _
    have hz : z ∈ Subfield.closure (Set.range φ ∪ Set.range μ) := by rw [hgen]; trivial
    exact (Subfield.closure_le (t := (adjoin κ (φ '' s ∪ Set.range μ)).toSubfield)).2 (Set.union_subset h1 h3) hz
  exact Algebra.EssFiniteType.of_comp κ (adjoin κ (Set.range μ)) L

theorem w868009 {k F : Type} [Field k] [Field F] [Algebra k F] (v : w877358 k F) (a : F)
    (h : a ∈ w770264 v) : v040221 v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [v040221, h, dite_true]

theorem w367969 {k F : Type} [Field k] [Field F] [Algebra k F] (v : w877358 k F) (a b : F)
    (ha : a ∈ w770264 v) (hb : b ∈ w770264 v) : v040221 v (a + b) = v040221 v a + v040221 v b := by
  rw [w868009 v _ (add_mem ha hb), w868009 v _ ha,
    w868009 v _ hb, ← map_add]
  rfl

theorem w783109 {k F : Type} [Field k] [Field F] [Algebra k F] (v : w877358 k F) (a b : F)
    (ha : a ∈ w770264 v) (hb : b ∈ w770264 v) : v040221 v (a * b) = v040221 v a * v040221 v b := by
  rw [w868009 v _ (mul_mem ha hb), w868009 v _ ha,
    w868009 v _ hb, ← map_mul]
  rfl

theorem w603317 {k F τ : Type} [Field k] [Field F] [Algebra k F] (v : w877358 k F)
    (x : τ → F) (hx : ∀ i, v.w961495 (x i) 0) (h : MvPolynomial τ k) :
    v040221 v (aeval x h) = aeval (fun i => v040221 v (x i)) h := by
  have hm : ∀ p : MvPolynomial τ k, aeval x p ∈ w770264 v := fun p =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 (w877358.w961495.aeval hx p))
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap k F a ∈ w770264 v := by simpa using hm (C a)
    rw [aeval_C, aeval_C, w868009 v _ hc]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact w367969 v _ _ (hm p) (hm q)
  | mul_X p i hp =>
    have hxi : x i ∈ w770264 v := by simpa using hm (X i)
    rw [map_mul, map_mul, ← hp, aeval_X, aeval_X]
    exact w783109 v _ _ (hm p) hxi

theorem w457720 {k F : Type} [Field k] [Field F] [Algebra k F] (v : w877358 k F) (y : F)
    (hy : v.w961495 y 0) : v040221 v y = 0 ↔ v.val y < 1 := by
  have hm : y ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 hy)
  rw [w868009 v y hm, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, ← not_le, e]

theorem w449784 {τ : Type} (μ : τ → L) (w : w877358 κ L) (h0 : ∀ s, w.w961495 (μ s) 0)
    (hind : AlgebraicIndependent κ fun s => v040221 w (μ s)) (c : adjoin κ (Set.range μ)) (hc : c ≠ 0) :
    w.val (c : L) = 1 := by
  have key : ∀ r : MvPolynomial τ κ, r ≠ 0 → w.val (aeval μ r) = 1 := by
    intro r hr
    have w112245 := w877358.w961495.aeval h0 r
    refine le_antisymm (w.w000389.1 w112245) (not_lt.1 fun hlt => hr ?_)
    have h1 := (w457720 w _ w112245).2 hlt
    rw [w603317 w μ h0 r] at h1
    exact algebraicIndependent_iff.1 hind r h1
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff κ μ (c : L)).1 c.2
  have hc' : (c : L) ≠ 0 := fun e => hc (Subtype.ext e)
  have hr : r ≠ 0 := by rintro rfl; simp [hrs] at hc'
  have hs : s ≠ 0 := by rintro rfl; simp [hrs] at hc'
  rw [hrs, map_div₀, key r hr, key s hs, div_one]

theorem w379031 {τ : Type} (μ : τ → L) (v : w877358 κ Φ) (w579066 : w877358 κ L)
    (h : ∀ c : adjoin κ (Set.range μ), c ≠ 0 → w579066.val (c : L) = 1) (ψ : v949032 v →ₐ[κ] v949032 w579066)
    (w005232 : Subfield.closure (Set.range ψ ∪ Set.range fun s => v040221 w579066 (μ s)) = ⊤)
    (hind : AlgebraicIndependent ψ.fieldRange fun s => v040221 w579066 (μ s)) :
    Module.finrank (adjoin κ (Set.range μ)) (v949032 (w741052 (adjoin κ (Set.range μ)) w579066 h)) =
      Module.finrank κ (v949032 v) := by
  set K := adjoin κ (Set.range μ) with hK
  set w := w741052 K w579066 h with hw
  let g : K →+* v949032 w579066 := algebraMap K (v949032 w)
  have hg : ∀ x : K, g x = v040221 w579066 (x : L) := fun x => by
    rw [w868009 w579066 (x : L) (w509576 w x : (x : L) ∈ w770264 w579066)]; rfl
  let ν : τ → v949032 w579066 := fun s => v040221 w579066 (μ s)
  let E : Subfield (v949032 w579066) := (algebraMap κ (v949032 w579066)).fieldRange
  let F : Subfield (v949032 w579066) := (ψ : v949032 v →+* v949032 w579066).fieldRange
  have hEF : E ≤ F := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap κ (v949032 v) c, ψ.commutes c⟩
  have w603313 : AlgebraicIndependent F ν := hind
  have hG : g.fieldRange = Subfield.closure (E ∪ Set.range ν) := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        obtain ⟨s, rfl⟩ := hy
        exact Subfield.subset_closure (Or.inr ⟨s, by rw [hg]⟩)
      | algebraMap c => exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
      | add y z hy hz ihy ihz =>
        have := add_mem ihy ihz
        rw [← map_add] at this
        exact this
      | inv y hy ihy =>
        have := inv_mem ihy
        rw [← map_inv₀] at this
        exact this
      | mul y z hy hz ihy ihz =>
        have := mul_mem ihy ihz
        rw [← map_mul] at this
        exact this
    · rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨algebraMap κ K c, rfl⟩
      · exact ⟨⟨μ s, subset_adjoin κ _ ⟨s, rfl⟩⟩, hg _⟩
  have hF : Subfield.closure (F ∪ Set.range ν) = ⊤ := by
    rw [← w005232, RingHom.coe_fieldRange]
    rfl
  have h1 : Module.finrank K (v949032 w) = Module.finrank g.fieldRange (v949032 w579066) :=
    Algebra.finrank_eq_of_equiv_equiv g.rangeRestrictFieldEquiv (RingEquiv.refl _) (by ext x; rfl)
  have h2 : Module.finrank κ (v949032 v) = Module.finrank (algebraMap κ (v949032 v)).fieldRange (v949032 v) :=
    Algebra.finrank_eq_of_equiv_equiv (algebraMap κ (v949032 v)).rangeRestrictFieldEquiv (RingEquiv.refl _)
      (by ext x; rfl)
  have w057408 : E = ((algebraMap κ (v949032 v)).fieldRange).map (ψ : v949032 v →+* v949032 w579066) := by
    rw [RingHom.map_fieldRange, AlgHom.comp_algebraMap]
  have w222509 : F = (⊤ : Subfield (v949032 v)).map (ψ : v949032 v →+* v949032 w579066) := RingHom.fieldRange_eq_map _
  rw [h1, h2, ← Subfield.relfinrank_top_right, ← Subfield.relfinrank_top_right, hG, ← hF,
    w106862 E F hEF ν w603313, w057408, w222509, Subfield.relfinrank_map_map]

theorem w822747 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (v : w877358 κ Φ) : ∃ w : w877358 (adjoin κ (Set.range μ)) L, (∀ a, w.v121985 (φ a) = v.v121985 a) ∧
      Module.finrank (adjoin κ (Set.range μ)) (v949032 w) = Module.finrank κ (v949032 v) ∧
      ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.w961495 (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.w961495 (P.coeff α) n := by
  obtain ⟨w579066, ψ, hG⟩ := w491607 hgen hμ v
  obtain ⟨-, w005232, w415612, -⟩ := v878938.spec hgen hG
  obtain ⟨⟨-, w953168⟩, -, h0, hind⟩ := hG
  have w162736 : AlgebraicIndependent κ fun s => v040221 w579066 (μ s) :=
    hind.restrictScalars (algebraMap κ ψ.fieldRange).injective
  have w789389 := fun (c : adjoin κ (Set.range μ)) (hc : c ≠ 0) => w449784 μ w579066 h0 w162736 c hc
  refine ⟨w741052 _ w579066 w789389, fun a => ?_, w379031 μ v w579066 w789389 ψ w005232 hind,
    fun P n => w415612 P n⟩
  have := w953168 a
  simp only [Nat.cast_one, one_mul] at this
  exact this

theorem w126234 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (w : w877358 (adjoin κ (Set.range μ)) L) (v : w877358 κ Φ) (e : ℕ)
    (h : w070328 φ (w700652 (adjoin κ (Set.range μ)) w) v e) :
    ∃ ψ, v878938 φ μ (w700652 (adjoin κ (Set.range μ)) w) v e ψ := by
  obtain ⟨ψ, hψ⟩ := w802534 φ h
  have hs : ∀ s, μ s ∈ adjoin κ (Set.range μ) := fun s => subset_adjoin κ _ (Set.mem_range_self s)
  have w112245 : ∀ s, (w700652 (adjoin κ (Set.range μ)) w).w961495 (μ s) 0 := fun s => by
    have := w.w133803 (⟨μ s, hs s⟩ : adjoin κ (Set.range μ))
    exact this
  refine ⟨ψ, h, hψ, w112245, ?_⟩
  have w707850 : AlgebraicIndependent κ μ :=
    AlgebraicIndependent.restrictScalars (K := φ.fieldRange) (algebraMap κ φ.fieldRange).injective hμ
  have hμK : AlgebraicIndependent κ (fun s => (⟨μ s, hs s⟩ : adjoin κ (Set.range μ))) :=
    AlgebraicIndependent.of_comp (adjoin κ (Set.range μ)).val w707850
  let f : adjoin κ (Set.range μ) →ₐ[κ] v949032 (w700652 (adjoin κ (Set.range μ)) w) :=
    { toRingHom := algebraMap (adjoin κ (Set.range μ)) (v949032 w)
      commutes' := fun c => by
        show IsLocalRing.residue _ _ = IsLocalRing.residue _ _
        congr 1 }
  have hf : Function.Injective f := (algebraMap (adjoin κ (Set.range μ)) (v949032 w)).injective
  have w418967 : (fun s => v040221 (w700652 (adjoin κ (Set.range μ)) w) (μ s)) =
      f ∘ fun s => (⟨μ s, hs s⟩ : adjoin κ (Set.range μ)) := by
    funext s
    have hm : μ s ∈ w770264 (w700652 (adjoin κ (Set.range μ)) w) := w112245 s
    simp only [v040221, hm, ↓reduceDIte]
    rfl
  have hind : AlgebraicIndependent κ (fun s => v040221 (w700652 (adjoin κ (Set.range μ)) w) (μ s)) := by
    rw [w418967]; exact hμK.map' hf
  have h0 : Algebra.trdeg κ (v949032 v) = 0 := by
    have := w015297 v
    rw [ht] at this
    by_contra w713276
    have h1 : (1 : Cardinal) ≤ Algebra.trdeg κ (v949032 v) := Cardinal.one_le_iff_ne_zero.mpr w713276
    have h2 : (1 : Cardinal) + 1 ≤ Algebra.trdeg κ (v949032 v) + 1 := by gcongr
    have h3 := le_trans h2 this
    norm_num at h3
  have : Algebra.IsAlgebraic κ (v949032 v) := trdeg_eq_zero_iff.mp h0
  have : Algebra.IsAlgebraic κ ψ.fieldRange := (AlgEquiv.ofInjectiveField ψ).isAlgebraic
  exact hind.extendScalars ψ.fieldRange

theorem w231963 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (w : w877358 (adjoin κ (Set.range μ)) L) : (∀ a, w.v121985 (φ a) = 0) ∨ ∃ v : w877358 κ Φ, ∀ a, w.v121985 (φ a) = v.v121985 a := by
  by_cases h0 : ∀ a, w.v121985 (φ a) = 0
  · exact Or.inl h0
  · right
    obtain ⟨v, e, hL⟩ := w243721 φ (w700652 _ w) (not_forall.mp h0)
    obtain ⟨ψ, hG⟩ := w126234 ht φ μ hμ w v e hL
    have he := (v878938.spec hgen hG).1
    subst he
    refine ⟨v, fun a => ?_⟩
    have := hL.2 a
    rw [Nat.cast_one, one_mul] at this
    exact this

theorem w189572 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (v : w877358 κ Φ) (w w' : w877358 (adjoin κ (Set.range μ)) L) (h : ∀ a, w.v121985 (φ a) = v.v121985 a)
    (h' : ∀ a, w'.v121985 (φ a) = v.v121985 a) : w = w' := by
  have hL : w070328 φ (w700652 _ w) v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact h a⟩
  have hL' : w070328 φ (w700652 _ w') v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact h' a⟩
  obtain ⟨ψ, hG⟩ := w126234 ht φ μ hμ w v 1 hL
  obtain ⟨ψ', hG'⟩ := w126234 ht φ μ hμ w' v 1 hL'
  have := (v878938.spec hgen hG).2.2.2 _ _ _ hG'
  exact w877358.ext (congrArg w877358.val this).symm

theorem w828500 (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) {K : IntermediateField κ L}
    (v : w877358 κ Φ) (w : w877358 K L)
    (hP : ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.w961495 (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.w961495 (P.coeff α) n)
    (y : τ → Φ) (n : ℤ) : w.w961495 (∑ s, μ s * φ (y s)) n ↔ ∀ s, v.w961495 (y s) n := by
  have he : eval₂ φ.toRingHom μ (∑ s, monomial (Finsupp.single s 1) (y s)) = ∑ s, μ s * φ (y s) := by
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval₂_monomial, Finsupp.prod_single_index (by simp)]
    simp [mul_comm]
  rw [← he, hP]
  constructor
  · intro h s
    have h1 := h (Finsupp.single s 1)
    rwa [coeff_sum, Finset.sum_eq_single s (fun s' _ hs' => by
      rw [coeff_monomial, if_neg]
      intro e
      exact hs' ((Finsupp.single_left_inj one_ne_zero).1 e)) (by simp), coeff_monomial, if_pos rfl] at h1
  · intro h α
    rw [coeff_sum]
    refine w877358.w961495.v078602 fun s _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact h s
    · exact v.w874764 n

theorem w221423 (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) {K : IntermediateField κ L}
    (v : w877358 κ Φ) (w : w877358 K L) (hw : ∀ a, w.v121985 (φ a) = v.v121985 a)
    (hP : ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.w961495 (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.w961495 (P.coeff α) n)
    {a : Finset Φ} (x0 : Φ) (y : τ → Φ) (hx0 : x0 ≠ 0) (ha0 : x0 ∈ a) (hy : ∀ s, y s ∈ a)
    (hay : ∀ z ∈ a, z = x0 ∨ ∃ s, y s = z) (u : L) (hu : u * φ x0 + ∑ s, μ s * φ (y s) = 0) :
    max 0 (-w.v121985 u) = v798554 v a + v.v121985 x0 := by
  set S := ∑ s, μ s * φ (y s) with w677583
  have hS := w828500 φ μ v w hP y
  have w112245 : ∀ z ∈ a, v.w961495 z (-v798554 v a) := fun z hz => w571773 v (Submodule.subset_span hz)
  obtain ⟨z, hza, w333658, w884877⟩ := w735181 v ⟨x0, ha0, hx0⟩
  have w195673 : -v798554 v a ≤ v.v121985 x0 := (v.v364476 hx0).1 (w112245 x0 ha0)
  have w018247 : φ x0 ≠ 0 := fun e => hx0 (φ.toRingHom.injective (by simpa using e))
  have hmul : φ x0 * u = -S := by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hu
  have w898539 : w.w961495 S (-v798554 v a) := (hS _).2 fun s => w112245 _ (hy s)
  rcases eq_or_lt_of_le w195673 with h | h
  · have hu0 : w.w961495 u 0 := by
      refine w877358.w961495.v058612 (u := φ x0) (m := -v798554 v a) ?_ ?_
      · rw [hmul, add_zero]; exact w898539.v480196
      · rw [w.v364476 w018247, hw]; omega
    rcases w.w520643.1 hu0 with e | e
    · rw [e]; simp; omega
    · omega
  · have hzx : z ≠ x0 := fun e => by rw [e] at w884877; omega
    obtain ⟨s, rfl⟩ := (hay z hza).resolve_left hzx
    have hn : ¬ w.w961495 S (-v798554 v a + 1) := fun hc => by
      have := (hS _).1 hc s
      rw [v.v364476 w333658] at this; omega
    have hS0 : S ≠ 0 := fun e => hn (by rw [e]; exact w.w874764 _)
    have hSo : w.v121985 S = -v798554 v a := by
      have h1 := (w.v364476 hS0).1 w898539
      have h2 : ¬ (-v798554 v a + 1 ≤ w.v121985 S) := fun hc => hn ((w.v364476 hS0).2 hc)
      omega
    have hu0 : u ≠ 0 := fun e => hS0 (by rw [e, mul_zero] at hmul; exact neg_eq_zero.1 hmul.symm)
    have ho := w.v232594 w018247 hu0
    rw [hmul, w.v755959, hSo, hw] at ho
    omega

theorem w424339 (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) (K : IntermediateField κ L)
    (hμK : ∀ s, μ s ∈ K) (w : w877358 K L) (hw : ∀ a, w.v121985 (φ a) = 0) (x0 : Φ) (y : τ → Φ) (hx0 : x0 ≠ 0)
    (u : L) (hu : u * φ x0 + ∑ s, μ s * φ (y s) = 0) : max 0 (-w.v121985 u) = 0 := by
  have w018247 : φ x0 ≠ 0 := fun e => hx0 (φ.toRingHom.injective (by simpa using e))
  have hmul : φ x0 * u = -∑ s, μ s * φ (y s) := by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hu
  have hS : w.w961495 (∑ s, μ s * φ (y s)) 0 := by
    refine w877358.w961495.v078602 fun s _ => ?_
    have h1 : w.w961495 (μ s) 0 := by
      have := w.w133803 (⟨μ s, hμK s⟩ : K)
      simpa using this
    have h2 : w.w961495 (φ (y s)) 0 := w.w520643.2 (by rw [hw]; exact Or.inr le_rfl)
    simpa using h1.mul h2
  have hu0 : w.w961495 u 0 := by
    refine w877358.w961495.v058612 (u := φ x0) (m := 0) ?_ ?_
    · rw [hmul, add_zero]; exact hS.v480196
    · rw [w.v364476 w018247, hw]; omega
  rcases w.w520643.1 hu0 with e | e
  · rw [e]; simp
  · omega

theorem w447651 (ht : Algebra.trdeg κ Φ = 1) {a : Finset Φ} (ha : w089809 a) : {v : w877358 κ Φ | v798554 v a ≠ 0}.Finite ∧
    (w204350 κ [a] : ℤ) = ∑ᶠ v : w877358 κ Φ, (Module.finrank κ (v949032 v) : ℤ) * v798554 v a := by
  obtain ⟨x0, w844165, hx0⟩ := ha
  let s0 : a := ⟨x0, w844165⟩
  have hF : ∀ i i' : Fin [a].length, i = i' := fun i i' => Fin.ext (by
    have h1 := i.2
    have h2 := i'.2
    simp only [List.length_singleton] at h1 h2
    omega)
  let w837908 : a → Fin [a].length := fun _ => 0
  let xa : a → Φ := fun s => (s : Φ)
  have w613110 : v954533 [a] w837908 xa := by
    intro i
    have hi : i = 0 := hF _ _
    subst hi
    ext z
    simp [w837908, xa]
  obtain ⟨L', _, _, j', w952561, hS⟩ := w791933 (κ := κ) w837908 xa (fun i => ⟨s0, hF _ _, hx0⟩)
  have hI := w123373 (fun c hc => by simp at hc; subst hc; exact ⟨x0, w844165, hx0⟩) (by simpa using ht) w613110 hS
  let b : Fin [a].length → a := fun _ => s0
  obtain ⟨hrel, hind, hgen⟩ := (w140555 b (fun i => ⟨hF _ _, hx0⟩)).1 hS
  let μ : {s : a // s ∉ Set.range b} → L' := fun s => w952561 s
  have hμ : AlgebraicIndependent j'.fieldRange μ := w248157 j' μ hind
  have w728969 : Subfield.closure (Set.range j' ∪ Set.range μ) = ⊤ := hgen
  let y : {s : a // s ∉ Set.range b} → Φ := fun s => (s.1 : Φ)
  have hy : ∀ s, y s ∈ a := fun s => s.1.2
  have hmem : ∀ s : a, s ∉ Set.range b ↔ s ≠ s0 := by
    intro s
    simp [b, eq_comm]
  have hay : ∀ z ∈ a, z = x0 ∨ ∃ s, y s = z := by
    intro z hz
    by_cases h : z = x0
    · exact Or.inl h
    · refine Or.inr ⟨⟨⟨z, hz⟩, (hmem _).2 fun e => h (congrArg Subtype.val e)⟩, rfl⟩
  have hu : w952561 s0 * j' x0 + ∑ s, μ s * j' (y s) = 0 := by
    have h0 : ∑ s : a, w952561 s * j' (xa s) = 0 := by
      have h1 := hrel 0
      first
        | rwa [Finset.filter_true_of_mem (fun s _ => hF (w837908 s) 0)] at h1
        | (convert h1 using 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext s; simp [hF (w837908 s) 0])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)] at h0
    rw [Finset.sum_subtype (Finset.univ.erase s0) (p := fun s => s ∉ Set.range b)
      (fun s => by
        show s ∈ Finset.univ.erase s0 ↔ s ∉ Set.range b
        rw [hmem s, Finset.mem_erase]
        simp)] at h0
    exact h0
  have hrange : Set.range w952561 = insert (w952561 s0) (Set.range μ) := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      by_cases h : s = s0
      · subst h; exact Or.inl rfl
      · exact Or.inr ⟨⟨s, (hmem s).2 h⟩, rfl⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · exact ⟨s0, rfl⟩
      · exact ⟨s.1, rfl⟩
  have : CharZero (adjoin κ (Set.range μ)) := w628137 _
  have : Algebra.EssFiniteType (adjoin κ (Set.range μ)) L' := w950548 j' μ w728969
  obtain ⟨w442020, w795580⟩ := w927641 (w281125 ht j' μ hμ w728969) (w952561 s0)
  have w237745 : (w204350 κ [a] : ℤ) = ∑ᶠ w : w877358 (adjoin κ (Set.range μ)) L',
      (Module.finrank (adjoin κ (Set.range μ)) (v949032 w) : ℤ) * max 0 (-w.v121985 (w952561 s0)) := by
    rw [hI, hrange, ← w143390]
    exact w795580
  choose G w608866 hGf w282145 using w822747 ht j' μ hμ w728969
  have w688041 : Function.Injective G := by
    intro v v' h
    apply w516694
    intro z
    rw [← w608866 v z, ← w608866 v' z, h]
  have w803365 : ∀ v, max 0 (-(G v).v121985 (w952561 s0)) = v798554 v a + v.v121985 x0 := fun v =>
    w221423 j' μ v (G v) (w608866 v) (w282145 v) x0 y hx0 w844165 hy hay _ hu
  have hsupp : ∀ w : w877358 (adjoin κ (Set.range μ)) L', max 0 (-w.v121985 (w952561 s0)) ≠ 0 → w ∈ Set.range G := by
    intro w hw
    rcases w231963 ht j' μ hμ w728969 w with h0 | ⟨v, w573381⟩
    · exact absurd (w424339 j' μ _ (fun s => (subset_adjoin κ (Set.range μ) ⟨s, rfl⟩ : μ s ∈ adjoin κ (Set.range μ))) w h0 x0 y hx0 _ hu) hw
    · exact ⟨v, w189572 ht j' μ hμ w728969 v _ _ (w608866 v) w573381⟩
  obtain ⟨w494229, w728137⟩ := w694682 ht hx0
  have w045833 : {v : w877358 κ Φ | v798554 v a ≠ 0}.Finite := by
    refine ((w442020.preimage w688041.injOn).union w494229).subset ?_
    intro v w573381
    by_contra hc
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hc
    apply w573381
    have h1 := w803365 v
    rw [max_eq_left (by omega)] at h1
    omega
  refine ⟨w045833, ?_⟩
  have hsub : Function.support (fun w : w877358 (adjoin κ (Set.range μ)) L' =>
      (Module.finrank (adjoin κ (Set.range μ)) (v949032 w) : ℤ) * max 0 (-w.v121985 (w952561 s0))) ⊆ Set.range G := by
    intro w hw
    exact hsupp w (right_ne_zero_of_mul hw)
  have key : ∀ F : w877358 (adjoin κ (Set.range μ)) L' → ℤ, Function.support F ⊆ Set.range G →
      ∑ᶠ w, F w = ∑ᶠ v, F (G v) := by
    intro F h
    rw [← finsum_mem_range w688041, ← finsum_mem_inter_support, Set.inter_eq_right.2 h, ← finsum_mem_univ,
      ← finsum_mem_inter_support, Set.univ_inter]
  rw [w237745, key _ hsub]
  simp_rw [hGf, w803365, mul_add]
  rw [finsum_add_distrib, w728137, add_zero]
  · exact w045833.subset fun v w573381 => right_ne_zero_of_mul w573381
  · exact w494229.subset fun v w573381 => right_ne_zero_of_mul w573381
theorem w471264 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (a : K)
    (h : a ∈ w770264 v) : v040221 v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [v040221, h, dite_true]

theorem w204712 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (a b : K)
    (ha : a ∈ w770264 v) (hb : b ∈ w770264 v) : v040221 v (a + b) = v040221 v a + v040221 v b := by
  rw [w471264 v _ (add_mem ha hb), w471264 v _ ha,
    w471264 v _ hb, ← map_add]
  rfl

theorem w931943 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (a b : K)
    (ha : a ∈ w770264 v) (hb : b ∈ w770264 v) : v040221 v (a * b) = v040221 v a * v040221 v b := by
  rw [w471264 v _ (mul_mem ha hb), w471264 v _ ha,
    w471264 v _ hb, ← map_mul]
  rfl

theorem w169257 {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K)
    (x : σ → K) (hx : ∀ i, v.w961495 (x i) 0) (h : MvPolynomial σ k) :
    v040221 v (aeval x h) = aeval (fun i => v040221 v (x i)) h := by
  have hm : ∀ p : MvPolynomial σ k, aeval x p ∈ w770264 v := fun p =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 (w877358.w961495.aeval hx p))
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap k K a ∈ w770264 v := by simpa using hm (C a)
    rw [aeval_C, aeval_C, w471264 v _ hc]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact w204712 v _ _ (hm p) (hm q)
  | mul_X p i hp =>
    have hxi : x i ∈ w770264 v := by simpa using hm (X i)
    rw [map_mul, map_mul, ← hp, aeval_X, aeval_X]
    exact w931943 v _ _ (hm p) hxi

theorem w842087 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (y : K)
    (hy : v.w961495 y 0) : v040221 v y = 0 ↔ v.val y < 1 := by
  have hm : y ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 hy)
  rw [w471264 v y hm, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, ← not_le, e]

theorem w536188 {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : w877358 κ L)
    (lam : σ → L) (h0 : ∀ s, w.w961495 (lam s) 0) (hi : AlgebraicIndependent κ fun s => v040221 w (lam s))
    (P : MvPolynomial σ κ) (hP : P ≠ 0) : w.val (aeval lam P) = 1 := by
  have w112245 : w.w961495 (aeval lam P) 0 := w877358.w961495.aeval h0 P
  have w418967 : v040221 w (aeval lam P) ≠ 0 := by
    rw [w169257 w lam h0 P]
    intro hz
    exact hP ((algebraicIndependent_iff.1 hi) P hz)
  rw [Ne, w842087 w _ w112245, not_lt] at w418967
  exact le_antisymm (w.w000389.1 w112245) w418967

theorem w828580 {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : w877358 κ L) (lam : σ → L)
    (h0 : ∀ s, w.w961495 (lam s) 0) (hi : AlgebraicIndependent κ fun s => v040221 w (lam s)) :
    AlgebraicIndependent κ lam ∧ ∀ q ∈ adjoin κ (Set.range lam), q ≠ 0 → w.val q = 1 := by
  refine ⟨algebraicIndependent_iff.2 fun P hP => ?_, fun q hq w190203 => ?_⟩
  · by_contra w713276
    have := w536188 w lam h0 hi P w713276
    rw [hP, map_zero] at this
    exact zero_ne_one this
  · obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hq
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq w190203 ⊢
    have hQ : (aeval lam) Q ≠ 0 := fun h => w190203 (by rw [h, div_zero])
    have hP : (aeval lam) P ≠ 0 := fun h => w190203 (by rw [h, zero_div])
    have hP' : P ≠ 0 := fun h => hP (by rw [h, map_zero])
    have hQ' : Q ≠ 0 := fun h => hQ (by rw [h, map_zero])
    rw [map_div₀, w536188 w lam h0 hi P hP', w536188 w lam h0 hi Q hQ',
      div_one]

theorem w224651 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (a b : K)
    (ha : a ∈ w770264 v) (hb : v.val b = 1) : v040221 v (a / b) = v040221 v a / v040221 v b := by
  have w055743 : b ≠ 0 := fun h => by rw [h, map_zero] at hb; exact zero_ne_one hb
  have w367314 : b ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 hb.le
  have hab : a / b ∈ w770264 v := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hb, div_one]
    exact (Valuation.mem_valuationSubring_iff _ _).1 ha
  have w877478 : v040221 v b ≠ 0 := by
    rw [Ne, w842087 v b (v.w000389.2 hb.le), hb]
    exact lt_irrefl 1
  have e : v040221 v a = v040221 v (a / b) * v040221 v b := by
    rw [← w931943 v _ _ hab w367314, div_mul_cancel₀ a w055743]
  rw [e, mul_div_cancel_right₀ _ w877478]

theorem w248505 {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : w877358 κ L) (lam : σ → L)
    (h0 : ∀ s, w.w961495 (lam s) 0) (hi : AlgebraicIndependent κ fun s => v040221 w (lam s)) :
    ∃ w' : w877358 (adjoin κ (Set.range lam)) L, w'.val = w.val ∧
      Module.finrank (adjoin κ (Set.range lam)) (v949032 w') =
        Module.finrank (adjoin κ (Set.range fun s => v040221 w (lam s))) (v949032 w) := by
  obtain ⟨-, w107972⟩ := w828580 w lam h0 hi
  let w' : w877358 (adjoin κ (Set.range lam)) L := ⟨w.val, w.surj, fun c hc => w107972 c.1 c.2 (by
    intro h; exact hc (Subtype.ext h))⟩
  refine ⟨w', rfl, ?_⟩
  have hmem : ∀ q : adjoin κ (Set.range lam), (q : L) ∈ w770264 w := fun q => by
    by_cases h : (q : L) = 0
    · rw [h]; exact zero_mem _
    · exact (Valuation.mem_valuationSubring_iff _ _).2 (w107972 q.1 q.2 h).le
  let g : adjoin κ (Set.range lam) →+* v949032 w := algebraMap (adjoin κ (Set.range lam)) (v949032 w')
  have hφ : ∀ q : adjoin κ (Set.range lam), g q = v040221 w (q : L) := fun q => by
    rw [w471264 w _ (hmem q)]; rfl
  have w920755 : ∀ P : MvPolynomial σ κ, v040221 w (aeval lam P) ∈ adjoin κ (Set.range fun s => v040221 w (lam s)) := by
    intro P
    rw [w169257 w lam h0 P]
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact (AlgHom.mem_range _).2 ⟨P, rfl⟩
  have w362870 : ∀ q : adjoin κ (Set.range lam), v040221 w (q : L) ∈ adjoin κ (Set.range fun s => v040221 w (lam s)) := by
    intro q
    obtain ⟨r, hr, s, hs, hq⟩ := mem_adjoin_iff_div.1 q.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq
    rw [hq]
    by_cases hQ : Q = 0
    · rw [hQ, map_zero, div_zero, w471264 w 0 (zero_mem _)]
      exact (map_zero (IsLocalRing.residue (w770264 w)) : _) ▸ zero_mem _
    · rw [w224651 w _ _ ((Valuation.mem_valuationSubring_iff _ _).2
        (w.w000389.1 (w877358.w961495.aeval h0 P))) (w536188 w lam h0 hi Q hQ)]
      exact div_mem (w920755 P) (w920755 Q)
  have hsurj : ∀ e ∈ adjoin κ (Set.range fun s => v040221 w (lam s)), ∃ q : adjoin κ (Set.range lam),
      v040221 w (q : L) = e := by
    intro e he
    have hle : Subfield.closure (Set.range (algebraMap κ (v949032 w)) ∪ Set.range fun s => v040221 w (lam s)) ≤
        g.fieldRange := by
      rw [Subfield.closure_le]
      refine Set.union_subset ?_ ?_
      · rintro _ ⟨c, rfl⟩
        refine RingHom.mem_fieldRange.2 ⟨algebraMap κ _ c, ?_⟩
        rw [hφ, IntermediateField.coe_algebraMap_apply, w471264 w _ (w509576 w c)]
        rfl
      · rintro _ ⟨s, rfl⟩
        exact RingHom.mem_fieldRange.2 ⟨⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩, hφ _⟩
    have w681963 : e ∈ (adjoin κ (Set.range fun s => v040221 w (lam s))).toSubfield := he
    rw [adjoin_toSubfield] at w681963
    obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.1 (hle w681963)
    exact ⟨q, by rw [← hφ]; exact hq⟩
  let f : adjoin κ (Set.range lam) →+* adjoin κ (Set.range fun s => v040221 w (lam s)) :=
    g.codRestrict _ (fun q => by rw [hφ]; exact w362870 q)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => g.injective (congrArg Subtype.val hab), fun e => ?_⟩
    obtain ⟨q, hq⟩ := hsurj e e.2
    exact ⟨q, Subtype.ext (by rw [← hq, ← hφ]; rfl)⟩
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl (v949032 w))
    (RingHom.ext fun q => rfl)

theorem w354467 {κ A R σ τ : Type} [Field κ] [Field A] [Field R] [Algebra κ A] [Algebra κ R]
    [Finite σ] (ψ : A →ₐ[κ] R) (μ : τ → R) (hμ : AlgebraicIndependent ψ.fieldRange μ) (lam : σ → R)
    (hfin : FiniteDimensional (adjoin κ (Set.range lam)) R)
    (hcard : Cardinal.mk σ ≤ Algebra.trdeg κ A + Cardinal.mk τ) : AlgebraicIndependent κ lam := by
  let f : A →ₐ[κ] ψ.fieldRange := ψ.codRestrict ψ.fieldRange.toSubalgebra (fun x => ψ.mem_fieldRange_self x)
  have hf : Function.Injective f := by
    intro a b h
    apply ψ.injective
    have := congrArg Subtype.val h
    exact this
  have h1 : Algebra.trdeg κ A ≤ Algebra.trdeg κ ψ.fieldRange := trdeg_le_of_injective f hf
  have h2 : Cardinal.mk τ ≤ Algebra.trdeg ψ.fieldRange R := hμ.cardinalMk_le_trdeg
  have h3 : Algebra.trdeg κ ψ.fieldRange + Algebra.trdeg ψ.fieldRange R ≤ Algebra.trdeg κ R :=
    trdeg_add_le
  have hle : Cardinal.mk σ ≤ Algebra.trdeg κ R :=
    hcard.trans ((add_le_add h1 h2).trans h3)
  have : Algebra.IsAlgebraic (adjoin κ (Set.range lam)) R := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range lam)) R :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).mp inferInstance
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite κ lam hle).1
theorem w303347 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) {a : K}
    (h : v.w961495 a 0) : a ∈ w770264 v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 h)

theorem w642549 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (a : K)
    (h : a ∈ w770264 v) : v040221 v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [v040221, h, dite_true]

theorem w262610 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (a b : K)
    (ha : v.w961495 a 0) (hb : v.w961495 b 0) : v040221 v (a + b) = v040221 v a + v040221 v b := by
  rw [w642549 v _ (add_mem (w303347 v ha) (w303347 v hb)),
    w642549 v _ (w303347 v ha), w642549 v _ (w303347 v hb),
    ← map_add]
  rfl

theorem w205485 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (a b : K)
    (ha : v.w961495 a 0) (hb : v.w961495 b 0) : v040221 v (a * b) = v040221 v a * v040221 v b := by
  rw [w642549 v _ (mul_mem (w303347 v ha) (w303347 v hb)),
    w642549 v _ (w303347 v ha), w642549 v _ (w303347 v hb),
    ← map_mul]
  rfl

theorem w083649 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) :
    v040221 v 0 = 0 := by
  rw [w642549 v 0 (zero_mem _)]
  exact map_zero _

theorem w906653 {k K α : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K)
    (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, v.w961495 (f a) 0) : v040221 v (∑ a ∈ s, f a) = ∑ a ∈ s, v040221 v (f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using w083649 v
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      w262610 v _ _ (hf a (by simp)) (w877358.w961495.v078602 fun b hb => hf b (by simp [hb])),
      ih fun b hb => hf b (by simp [hb])]

theorem w889961 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) (y : K)
    (hy : y ≠ 0) (ho : v.v121985 y = 0) : v040221 v y ≠ 0 := by
  have hy0 : v.w961495 y 0 := (v.v364476 hy).2 ho.ge
  rw [w642549 v y (w303347 v hy0), Ne, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, not_not, ← e, v.v994837 hy, ho]
  simp

theorem w897359.w290733 {π : σ → Fin l.length} (hl : ∀ c ∈ l, w089809 c) (hx : v954533 l π x) (h : w897359 j.toRingHom π x lam)
    (v : w877358 κ Φ) (w573381 : wt l v ≠ 0) : AlgebraicIndependent κ lam ∧ ∃ w : w877358 (adjoin κ (Set.range lam)) L,
      (∀ a, w.v121985 (j a) = v.v121985 a) ∧ Module.finrank (adjoin κ (Set.range lam)) (v949032 w) = wt l v := by
  classical
  have hT : ∀ i : Fin l.length, w089809 (l.get i) := fun i => hl _ (List.get_mem l i)
  have hmem : ∀ s, x s ∈ l.get (π s) := by
    intro s
    have : x s ∈ x '' {t | π t = π s} := ⟨s, rfl, rfl⟩
    rw [hx (π s)] at this
    exact_mod_cast this
  have w055743 : ∀ i, ∃ s, π s = i ∧ x s ≠ 0 ∧ v.v121985 (x s) = -v798554 v (l.get i) := by
    intro i
    obtain ⟨y, hy, hy0, hyo⟩ := w735181 v (hT i)
    have hy' : y ∈ x '' {s | π s = i} := by rw [hx i]; exact_mod_cast hy
    obtain ⟨s, hs, rfl⟩ := hy'
    exact ⟨s, hs, hy0, hyo⟩
  choose b w398812 hbx hbo using w055743
  obtain ⟨p, w218842⟩ : ∃ p : σ → ℤ, p = fun s => v798554 v (l.get (π s)) := ⟨_, rfl⟩
  have hp : ∀ s, p s = v798554 v (l.get (π s)) := fun s => by rw [w218842]
  have w112245 : ∀ s, v.w961495 (x s) (-p s) := fun s => by rw [hp]; exact w571773 v (Submodule.subset_span (hmem s))
  have hu : ∀ m : ℤ, v.w961495 (v.w405995 ^ m) m := fun m => by
    rw [v.v364476 (zpow_ne_zero _ v.w366030), w877358.w674486, w877358.w732602, mul_one]
  have w966046 : ∀ s, v.w961495 (x s * v.w405995 ^ p s) 0 := fun s => by
    simpa using (w112245 s).mul (hu (p s))
  have w755456 : ∀ i, v.v121985 (x (b i) * v.w405995 ^ p (b i)) = 0 ∧ x (b i) * v.w405995 ^ p (b i) ≠ 0 := by
    intro i
    have w713276 : v.w405995 ^ p (b i) ≠ 0 := zpow_ne_zero _ v.w366030
    refine ⟨?_, mul_ne_zero (hbx i) w713276⟩
    rw [v.v232594 (hbx i) w713276, w877358.w674486, w877358.w732602, hbo i, hp, w398812 i]
    ring
  have w499321 := h.rel
  obtain ⟨hrel, hind, hgen⟩ := (w140555 (j := j.toRingHom) b fun i => ⟨w398812 i, hbx i⟩).1 h
  have w728969 : Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) = ⊤ := hgen
  have w105903 : AlgebraicIndependent j.fieldRange fun s : {s // s ∉ Set.range b} => lam s := by
    exact hind
  obtain ⟨w₀, ψ, G⟩ := w491607 w728969 w105903 v
  have w938601 := v878938.spec w728969 G
  have w953168 : ∀ a, w₀.v121985 (j a) = v.v121985 a := fun a => by simpa using G.1.2 a
  have w415612 : ∀ a n, w₀.w961495 (j a) n ↔ v.w961495 a n := fun a n => by
    rw [w₀.w520643, v.w520643, w953168, map_eq_zero]
  obtain ⟨Y, w850221⟩ : ∃ Y : σ → L, Y = fun s => j (x s * v.w405995 ^ p s) := ⟨_, rfl⟩
  have w356727 : ∀ s, Y s = j (x s * v.w405995 ^ p s) := fun s => by rw [w850221]
  have hY : ∀ s, w₀.w961495 (Y s) 0 := fun s => by rw [w356727]; exact (w415612 _ _).2 (w966046 s)
  have w813154 : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0 := fun i => by
    convert hrel i using 3
  have w881007 : ∀ i, ∑ t with π t = i, lam t * Y t = 0 := by
    intro i
    have e : ∀ t ∈ Finset.univ.filter (fun t => π t = i),
        lam t * Y t = (lam t * j (x t)) * j (v.w405995 ^ v798554 v (l.get i)) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [w356727, hp, ht.2, map_mul]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, w813154 i, zero_mul]
  have hnb : ∀ i t, π t = i → t ≠ b i → t ∉ Set.range b := by
    rintro i t hti w802162 ⟨i', rfl⟩
    exact w802162 (by rw [← hti, w398812 i'])
  have w740422 : ∀ s, w₀.w961495 (lam s) 0 := by
    intro s
    by_cases hs : s ∈ Set.range b
    swap
    · exact G.2.2.1 ⟨s, hs⟩
    obtain ⟨i, rfl⟩ := hs
    have hsplit := w881007 i
    rw [← Finset.add_sum_erase (Finset.univ.filter fun t => π t = i) (fun t => lam t * Y t)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, w398812 i⟩)] at hsplit
    have w220781 : w₀.w961495 (∑ t ∈ (Finset.univ.filter fun t => π t = i).erase (b i), lam t * Y t) 0 := by
      refine w877358.w961495.v078602 fun t ht => ?_
      obtain ⟨w802162, ht'⟩ := Finset.mem_erase.1 ht
      have hti := (Finset.mem_filter.1 ht').2
      simpa using (G.2.2.1 ⟨t, hnb i t hti w802162⟩).mul (hY t)
    have w728137 : w₀.w961495 (Y (b i) * lam (b i)) (0 + 0) := by
      rw [mul_comm, eq_neg_of_add_eq_zero_left hsplit]
      simpa using w220781.v480196
    refine w728137.v058612 ?_
    have w569949 : Y (b i) ≠ 0 := by rw [w356727]; exact (map_ne_zero j).2 (w755456 i).2
    rw [w₀.v364476 w569949, w356727, w953168, (w755456 i).1]
    norm_num
  have hlen : (l.map (w564173 v)).length = l.length := List.length_map _
  obtain ⟨π', hπ'⟩ : ∃ π' : σ → Fin (l.map (w564173 v)).length, π' = fun s => Fin.cast hlen.symm (π s) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Fin (l.map (w564173 v)).length → σ, b' = fun i => b (Fin.cast hlen i) := ⟨_, rfl⟩
  have w085909 : ∀ s i, π' s = i ↔ π s = Fin.cast hlen i := by
    intro s i
    rw [hπ', Fin.ext_iff, Fin.ext_iff]
    simp
  have hrange : Set.range b' = Set.range b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, by rw [hb']⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast hlen.symm i, by rw [hb']; simp⟩
  have hres : ∀ s, ψ (v040221 v (x s * v.w405995 ^ p s)) = v040221 w₀ (Y s) := fun s => by rw [w356727]; exact G.2.1 _
  have w989066 : ∀ i, ∑ t with π' t = i, v040221 w₀ (lam t) * ψ (v040221 v (x t * v.w405995 ^ p t)) = 0 := by
    intro i
    have hf : (Finset.univ.filter fun t => π' t = i) = Finset.univ.filter fun t => π t = Fin.cast hlen i := by
      ext t
      simp [w085909]
    rw [hf]
    have e : ∀ t ∈ Finset.univ.filter (fun t => π t = Fin.cast hlen i),
        v040221 w₀ (lam t) * ψ (v040221 v (x t * v.w405995 ^ p t)) = v040221 w₀ (lam t * Y t) := by
      intro t _
      rw [hres, w205485 w₀ _ _ (w740422 t) (hY t)]
    rw [Finset.sum_congr rfl e, ← w906653 w₀ _ _ fun t _ => (w740422 t).mul (hY t) |>.mono (by norm_num),
      w881007 (Fin.cast hlen i), w083649]
  have w917417 : ∀ i, π' (b' i) = i ∧ v040221 v (x (b' i) * v.w405995 ^ p (b' i)) ≠ 0 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [w085909, hb']
      exact w398812 _
    · rw [hb']
      exact w889961 v _ (w755456 _).2 (w755456 _).1
  have w871936 : w897359 ψ.toRingHom π' (fun s => v040221 v (x s * v.w405995 ^ p s)) (fun s => v040221 w₀ (lam s)) := by
    refine (w140555 b' w917417).2 ⟨fun i => ?_, ?_, ?_⟩
    · convert w989066 i using 3
    · rw [hrange]
      exact G.2.2.2
    · rw [hrange]
      exact w938601.2.1
  have w613110 : v954533 (l.map (w564173 v)) π' (fun s => v040221 v (x s * v.w405995 ^ p s)) := by
    intro i
    have e1 : (l.map (w564173 v)).get i = w564173 v (l.get (Fin.cast hlen i)) := by
      simp [List.get_eq_getElem]
    rw [e1, w564173, Finset.coe_image, ← hx (Fin.cast hlen i), Set.image_image]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := (w085909 s i).1 hs
      exact ⟨s, hs', by rw [hp, hs']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (w085909 s i).2 hs, by rw [hp, hs]⟩
  have hl' : ∀ c ∈ l.map (w564173 v), w089809 c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact w008988 v (hl a ha)
  have ht : Algebra.trdeg κ (v949032 v) = ((l.map (w564173 v)).length : Cardinal) := by
    have hv' := w573381
    unfold wt w204350 at hv'
    split_ifs at hv' with hc
    · exact hc.1
    · exact absurd rfl hv'
  have hwt : wt l v = Module.finrank (adjoin κ (Set.range fun s => v040221 w₀ (lam s))) (v949032 w₀) :=
    w123373 (j := ψ) hl' ht w613110 w871936
  have hfin : FiniteDimensional (adjoin κ (Set.range fun s => v040221 w₀ (lam s))) (v949032 w₀) :=
    Module.finite_of_finrank_pos (by rw [← hwt]; exact Nat.pos_of_ne_zero w573381)
  have hcard : Cardinal.mk σ ≤ Algebra.trdeg κ (v949032 v) + Cardinal.mk {s // s ∉ Set.range b} := by
    rw [ht, ← Cardinal.mk_sum_compl (Set.range b)]
    refine add_le_add ?_ le_rfl
    refine Cardinal.mk_range_le.trans ?_
    simp [hlen]
  have w073064 := w354467 ψ (fun s : {s // s ∉ Set.range b} => v040221 w₀ (lam s)) G.2.2.2
    (fun s => v040221 w₀ (lam s)) hfin hcard
  obtain ⟨w, w559861, w842905⟩ := w248505 w₀ lam w740422 w073064
  refine ⟨(w828580 w₀ lam w740422 w073064).1, w, fun a => ?_, ?_⟩
  · have := w953168 a
    simp only [w877358.v121985] at this ⊢
    rw [w559861]
    exact this
  · rw [w842905, hwt]
def w647388 {E : IntermediateField κ L} (w : w877358 E L) : w877358 κ L :=
  ⟨w.val, w.surj, fun c hc => by
    have h1 : algebraMap κ E c ≠ 0 := by simpa using hc
    simpa using w.const (algebraMap κ E c) h1⟩

theorem w712485 {E M : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) (a : M) :
    a ∈ w770264 v ↔ v.w961495 a 0 := by
  rw [v.w000389]; exact Iff.rfl

theorem w614438 {E M : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) {a : M}
    (h : v.w961495 a 0) : v040221 v a = IsLocalRing.residue (w770264 v) ⟨a, (w712485 v a).2 h⟩ := by
  simp [v040221, (w712485 v a).2 h]

theorem w161058 {E M : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) {a b : M}
    (ha : v.w961495 a 0) (hb : v.w961495 b 0) : v040221 v (a + b) = v040221 v a + v040221 v b := by
  rw [w614438 v ha, w614438 v hb, w614438 v (ha.add hb), ← map_add]
  rfl

theorem w585809 {E M : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) {a b : M}
    (ha : v.w961495 a 0) (hb : v.w961495 b 0) : v040221 v (a * b) = v040221 v a * v040221 v b := by
  have hab : v.w961495 (a * b) 0 := by simpa using ha.mul hb
  rw [w614438 v ha, w614438 v hb, w614438 v hab, ← map_mul]
  rfl

theorem w624763 {E M : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) :
    v040221 v (0 : M) = 0 := by
  rw [w614438 v (v.w874764 0)]; exact map_zero _

theorem w260842 {E M : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) :
    v040221 v (1 : M) = 1 := by
  rw [w614438 v v.w520859]; exact map_one _

theorem w857803 {E M τ : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) (s : Finset τ)
    (f : τ → M) (hf : ∀ i ∈ s, v.w961495 (f i) 0) : v040221 v (∑ i ∈ s, f i) = ∑ i ∈ s, v040221 v (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using w624763 v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, w161058 v (hf i (by simp))
      (w877358.w961495.v078602 fun k hk => hf k (by simp [hk])), ih fun k hk => hf k (by simp [hk])]

theorem w331334 {E M : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) (c : E) :
    v040221 v (algebraMap E M c) = algebraMap E (v949032 v) c := by
  rw [w614438 v (v.w133803 c)]; rfl

theorem w189787 {E M : Type} [Field E] [Field M] [Algebra E M] (v : w877358 E M) {a : M}
    (ha : v.w961495 a 0) : v040221 v a = 0 ↔ v.w961495 a 1 := by
  rw [w614438 v ha, IsLocalRing.residue_eq_zero_iff, v.w263539, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro hu
    by_contra hlt
    have h1 : v.val a = 1 := le_antisymm ((v.w000389).1 ha) (not_lt.1 hlt)
    have ha0 : a ≠ 0 := fun e => by simp [e] at h1
    apply hu
    refine ⟨⟨⟨a, (w712485 v a).2 ha⟩, ⟨a⁻¹, ?_⟩, ?_, ?_⟩, rfl⟩
    · change v.val a⁻¹ ≤ 1
      rw [map_inv₀, h1, inv_one]
    · exact Subtype.ext (mul_inv_cancel₀ ha0)
    · exact Subtype.ext (inv_mul_cancel₀ ha0)
  · intro hlt hu
    obtain ⟨u, hu'⟩ := hu
    have h2 : ((u⁻¹ : (w770264 v)ˣ) : w770264 v).1 * a = 1 := by
      have e1 : a = ((u : w770264 v)).1 := by rw [hu']
      rw [e1]; exact congrArg Subtype.val u.inv_mul
    have h3 : v.val (((u⁻¹ : (w770264 v)ˣ) : w770264 v).1) ≤ 1 := (((u⁻¹ : (w770264 v)ˣ) : w770264 v)).2
    have h4 := congrArg v.val h2
    rw [map_mul, map_one] at h4
    have : v.val (((u⁻¹ : (w770264 v)ˣ) : w770264 v).1) * v.val a < 1 := by
      calc _ ≤ v.val a := mul_le_of_le_one_left' h3
        _ < 1 := hlt
    exact absurd h4 (ne_of_lt this)

theorem w662637 {E : IntermediateField κ L} (w : w877358 E L) {k : L} (hk : k ∈ E) :
    (w647388 w).w961495 k 0 := by
  by_cases h0 : k = 0
  · simp [h0]
  rw [w877358.w000389]
  exact le_of_eq (w.const ⟨k, hk⟩ fun e => h0 (congrArg Subtype.val e))

theorem w950106 {E : IntermediateField κ L} (w : w877358 E L) {k : L} (hk : k ∈ E) (h0 : k ≠ 0) :
    (w647388 w).val k = 1 :=
  w.const ⟨k, hk⟩ fun e => h0 (congrArg Subtype.val e)

def w450482 {E : IntermediateField κ L} (w : w877358 E L) : E →ₐ[κ] v949032 (w647388 w) where
  toFun k := v040221 (w647388 w) k
  map_one' := w260842 _
  map_mul' a b := w585809 _ (w662637 w a.2) (w662637 w b.2)
  map_zero' := w624763 _
  map_add' a b := w161058 _ (w662637 w a.2) (w662637 w b.2)
  commutes' c := w331334 _ c

theorem w790599 {E : IntermediateField κ L} (w : w877358 E L) (k : E) :
    w450482 w k = v040221 (w647388 w) k := rfl

theorem w223536 (lam : σ → L) (w : w877358 (adjoin κ (Set.range lam)) L)
    (hi : AlgebraicIndependent κ lam) : AlgebraicIndependent κ fun s => v040221 (w647388 w) (lam s) := by
  have h1 : AlgebraicIndependent κ
      (fun s => (⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin κ (Set.range lam))) := by
    apply AlgebraicIndependent.of_comp (adjoin κ (Set.range lam)).val
    exact hi
  have h2 := h1.map' (f := w450482 w) (RingHom.injective _)
  have e : (⇑(w450482 w) ∘ fun s => (⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin κ (Set.range lam))) =
      fun s => v040221 (w647388 w) (lam s) := by
    funext s
    exact w790599 w _
  rw [e] at h2
  exact h2

theorem w822272 (lam : σ → L) (w : w877358 (adjoin κ (Set.range lam)) L) {k : L}
    (hk : k ∈ adjoin κ (Set.range lam)) :
    v040221 (w647388 w) k ∈ adjoin κ (Set.range fun s => v040221 (w647388 w) (lam s)) := by
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨s, rfl⟩
  | algebraMap c =>
    rw [w331334]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [w161058 _ (w662637 w hx) (w662637 w hy)]
    exact add_mem ihx ihy
  | inv x hx ih =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero, w624763]
      exact zero_mem _
    have hxi : x⁻¹ ∈ adjoin κ (Set.range lam) := inv_mem hx
    have e1 := w585809 (w647388 w) (w662637 w hx)
      (w662637 w hxi)
    rw [mul_inv_cancel₀ h0, w260842] at e1
    rw [eq_inv_of_mul_eq_one_right e1.symm]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [w585809 _ (w662637 w hx) (w662637 w hy)]
    exact mul_mem ihx ihy

theorem w396295 (lam : σ → L) (w : w877358 (adjoin κ (Set.range lam)) L)
    (hfin : Module.Finite (adjoin κ (Set.range lam)) (v949032 w)) :
    FiniteDimensional (adjoin κ (Set.range fun s => v040221 (w647388 w) (lam s)))
      (v949032 (w647388 w)) := by
  set S := adjoin κ (Set.range fun s => v040221 (w647388 w) (lam s))
  have hmem : ∀ k : adjoin κ (Set.range lam),
      (algebraMap (adjoin κ (Set.range lam)) (v949032 w) k : v949032 (w647388 w)) ∈ S := by
    intro k
    have e1 : (algebraMap (adjoin κ (Set.range lam)) (v949032 w) k : v949032 (w647388 w)) =
        v040221 (w647388 w) (k : L) := (w331334 w k).symm
    rw [e1]
    exact w822272 lam w k.2
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  rintro m -
  have hm : m ∈ Submodule.span (adjoin κ (Set.range lam)) (s : Set (v949032 w)) := by rw [hs]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul k x _ hx =>
    convert Submodule.smul_mem _ (⟨_, hmem k⟩ : S) hx using 1
    exact Algebra.smul_def (A := v949032 w) k x

theorem w062106 {F M τ : Type} [Field F] [Field M] [Algebra F M] (μ : τ → M) :
    Algebra.IsAlgebraic (Algebra.adjoin F (Set.range fun i => (⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin F (Set.range μ)))) (IntermediateField.adjoin F (Set.range μ)) := by
  set E := IntermediateField.adjoin F (Set.range μ)
  set μ' : τ → E := fun i => ⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin F (Set.range μ') = ⊤ := by
    rw [eq_top_iff]
    intro e _
    have h1 : (e : M) ∈ (IntermediateField.adjoin F (Set.range μ')).map E.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', w681963, hee⟩ := h1
    have : e' = e := Subtype.ext hee
    rw [← this]; exact w681963
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨fun e => ?_⟩
  have he : e ∈ IntermediateField.adjoin F (Set.range μ') := by rw [htop]; trivial
  exact (isAlgebraic_algebraMap (⟨e, he⟩ : IntermediateField.adjoin F (Set.range μ')))

theorem w906501 {M τ ρ : Type} [Field M] [Algebra κ M] [Finite τ] [Finite ρ]
    (F : IntermediateField κ M) (μ : τ → M) (lm : ρ → M) (hlm : AlgebraicIndependent κ lm)
    (hmem : ∀ s, lm s ∈ IntermediateField.adjoin F (Set.range μ))
    (hcard : Algebra.trdeg κ F + Cardinal.mk τ ≤ Cardinal.mk ρ) :
    AlgebraicIndependent F μ ∧ Algebra.trdeg κ F + Cardinal.mk τ = Cardinal.mk ρ := by
  set E := IntermediateField.adjoin F (Set.range μ)
  set μ' : τ → E := fun i => ⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩
  have := w062106 (F := F) μ
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  have h1 : Algebra.trdeg F E ≤ Cardinal.mk τ :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (Set.range μ')).trans Cardinal.mk_range_le
  set w424811 : ρ → E := fun s => ⟨lm s, hmem s⟩
  have w083024 : AlgebraicIndependent κ w424811 := by
    have : lm = (E.val.restrictScalars κ) ∘ w424811 := rfl
    rw [this] at hlm
    exact hlm.of_comp
  have h2 : Cardinal.mk ρ ≤ Algebra.trdeg κ E := w083024.cardinalMk_le_trdeg
  have h3 : Algebra.trdeg κ F + Algebra.trdeg F E = Algebra.trdeg κ E := by
    have : FaithfulSMul κ F := (faithfulSMul_iff_algebraMap_injective κ F).2 (algebraMap κ F).injective
    have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
    exact trdeg_add_eq κ F (A := E)
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.1 (Cardinal.mk_lt_aleph0 (α := ρ))
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 (Cardinal.mk_lt_aleph0 (α := τ))
  have hF : Algebra.trdeg κ F < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans hcard) (Cardinal.mk_lt_aleph0)
  have hE : Algebra.trdeg F E < Cardinal.aleph0 := lt_of_le_of_lt h1 Cardinal.mk_lt_aleph0
  obtain ⟨f, hf⟩ := Cardinal.lt_aleph0.1 hF
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.1 hE
  rw [hr, ht, hf] at hcard
  rw [he, ht] at h1
  rw [hr, ← h3, hf, he] at h2
  norm_cast at hcard h1 h2
  have het : e = t := by omega
  refine ⟨?_, by rw [hr, ht, hf]; norm_cast; omega⟩
  have hle : Cardinal.mk τ ≤ Algebra.trdeg F E := by rw [ht, he, het]
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F μ' hle
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  exact hB.1.map' (f := E.val) Subtype.val_injective

theorem w867929 {A M τ : Type} [Field A] [Field M] [Finite τ] (f : A →+* M) (μ : τ → M)
    (hμ : AlgebraicIndependent f.fieldRange μ) (hgen : Subfield.closure (Set.range f ∪ Set.range μ) = ⊤) :
    Algebra.trdeg f.fieldRange M = Cardinal.mk τ := by
  set F := f.fieldRange
  have htop : IntermediateField.adjoin F (Set.range μ) = ⊤ := by
    rw [eq_top_iff]
    intro e _
    have h : Subfield.closure (Set.range f ∪ Set.range μ) ≤ (IntermediateField.adjoin F (Set.range μ)).toSubfield := by
      rw [Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact (IntermediateField.adjoin F (Set.range μ)).algebraMap_mem ⟨f a, ⟨a, rfl⟩⟩
      · exact IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
    exact h (by rw [hgen]; trivial)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range μ)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun e => ?_⟩
    have he : e ∈ IntermediateField.adjoin F (Set.range μ) := by rw [htop]; trivial
    exact (isAlgebraic_algebraMap (⟨e, he⟩ : IntermediateField.adjoin F (Set.range μ)))
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F μ hμ.cardinalMk_le_trdeg
  exact hB.cardinalMk_eq_trdeg.symm

theorem w209188 {A M τ : Type} [Field A] [Field M] [Algebra κ A] [Algebra κ M] (f : A →ₐ[κ] M)
    (μ : τ → M) : AlgebraicIndependent f.fieldRange μ ↔ AlgebraicIndependent f.toRingHom.fieldRange μ := Iff.rfl

theorem w975662 {π : σ → Fin l.length} (hx : v954533 l π x) (h : w897359 j.toRingHom π x lam)
    (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) (hi : AlgebraicIndependent κ lam)
    (w : w877358 (adjoin κ (Set.range lam)) L) (v : w877358 κ Φ) (e : ℕ) (hL : w070328 j (w647388 w) v e)
    (ψ : v949032 v →ₐ[κ] v949032 (w647388 w))
    (hψ : ∀ a, ψ (v040221 v a) = v040221 (w647388 w) (j a)) (b : Fin l.length → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0 ∧ v.v121985 (x (b i)) = -v798554 v (l.get i)) :
    (∀ i, ∑ s with π s = i, v040221 (w647388 w) (lam s) *
      ψ (v040221 v (x s * v.w405995 ^ v798554 v (l.get i))) = 0) ∧
    AlgebraicIndependent ψ.fieldRange (fun s : {s // s ∉ Set.range b} => v040221 (w647388 w) (lam s)) ∧
    Algebra.trdeg κ ψ.fieldRange + Cardinal.mk {s // s ∉ Set.range b} = Fintype.card σ := by
  have w240645 : ∀ s, (w647388 w).w961495 (lam s) 0 := fun s => w662637 w (subset_adjoin _ _ ⟨s, rfl⟩)
  have w053256 : ∀ s, x s ∈ l.get (π s) := by
    intro s
    have h' : x s ∈ x '' {s' | π s' = π s} := ⟨s, rfl, rfl⟩
    rw [hx (π s)] at h'
    exact h'
  have hyv : ∀ s, v.w961495 (x s * v.w405995 ^ v798554 v (l.get (π s))) 0 := by
    intro s
    have h1 := w571773 v (Submodule.subset_span (w053256 s))
    have h2 : v.w961495 (v.w405995 ^ v798554 v (l.get (π s))) (v798554 v (l.get (π s))) := by
      rw [v.v364476 (zpow_ne_zero _ v.w366030), v.w674486, v.w732602, mul_one]
    simpa using h1.mul h2
  have hyw : ∀ a, v.w961495 a 0 → (w647388 w).w961495 (j a) 0 := by
    intro a ha
    by_cases a0 : a = 0
    · simp [a0]
    rw [(w647388 w).v364476 ((map_ne_zero j).2 a0), hL.2 a]
    rw [v.v364476 a0] at ha
    exact mul_nonneg (by positivity) ha
  have hrel : ∀ i, ∑ s with π s = i, v040221 (w647388 w) (lam s) * ψ (v040221 v (x s * v.w405995 ^ v798554 v (l.get i))) = 0 := by
    intro i
    have h0 := h.rel i
    have h1 : ∑ s with π s = i, lam s * j (x s * v.w405995 ^ v798554 v (l.get i)) = 0 := by
      have w918091 : ∑ s with π s = i, lam s * j (x s) = 0 := by
        rw [← h0]
        exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
      simp_rw [map_mul, ← mul_assoc]
      rw [← Finset.sum_mul, w918091, zero_mul]
    have w415612 : ∀ s ∈ Finset.univ.filter (fun s => π s = i), v.w961495 (x s * v.w405995 ^ v798554 v (l.get i)) 0 := by
      intro s hs
      have hs' : π s = i := (Finset.mem_filter.1 hs).2
      have := hyv s
      rwa [hs'] at this
    have h2 := congrArg (v040221 (w647388 w)) h1
    rw [w857803 _ _ _ (fun s hs => by simpa using (w240645 s).mul (hyw _ (w415612 s hs))),
      w624763] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [w585809 _ (w240645 s) (hyw _ (w415612 s hs)), hψ]
  have hyb : ∀ i, ψ (v040221 v (x (b i) * v.w405995 ^ v798554 v (l.get i))) ≠ 0 := by
    intro i
    have hy0 : v.w961495 (x (b i) * v.w405995 ^ v798554 v (l.get i)) 0 := by
      have := hyv (b i)
      rwa [(hb i).1] at this
    rw [map_ne_zero, Ne, w189787 v hy0,
      v.v364476 (mul_ne_zero (hb i).2.1 (zpow_ne_zero _ v.w366030)),
      v.v232594 (hb i).2.1 (zpow_ne_zero _ v.w366030), v.w674486, v.w732602, (hb i).2.2]
    omega
  have w880015 : Function.Injective b := fun i i' e' => by
    rw [← (hb i).1, ← (hb i').1, e']
  have hmem : ∀ s, v040221 (w647388 w) (lam s) ∈ IntermediateField.adjoin ψ.fieldRange
      (Set.range fun s : {s // s ∉ Set.range b} => v040221 (w647388 w) (lam s)) := by
    intro s
    by_cases hs : s ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hs
      have hr := hrel i
      have w521748 : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
      rw [← Finset.add_sum_erase _ _ w521748] at hr
      have hc := hyb i
      have e1 : v040221 (w647388 w) (lam (b i)) = -(∑ s ∈ (Finset.univ.filter fun s => π s = i).erase (b i),
          v040221 (w647388 w) (lam s) * ψ (v040221 v (x s * v.w405995 ^ v798554 v (l.get i)))) /
          ψ (v040221 v (x (b i) * v.w405995 ^ v798554 v (l.get i))) := by
        rw [eq_div_iff hc]
        linear_combination hr
      rw [e1]
      have w115941 : ∀ z, ψ z ∈ IntermediateField.adjoin ψ.fieldRange
          (Set.range fun s : {s // s ∉ Set.range b} => v040221 (w647388 w) (lam s)) := fun z =>
        (IntermediateField.adjoin ψ.fieldRange _).algebraMap_mem ⟨ψ z, AlgHom.mem_fieldRange.2 ⟨z, rfl⟩⟩
      refine div_mem (neg_mem (sum_mem fun s hs' => mul_mem ?_ (w115941 _))) (w115941 _)
      have hs1 := Finset.mem_erase.1 hs'
      have w344415 : π s = i := (Finset.mem_filter.1 hs1.2).2
      have w874173 : s ∉ Set.range b := by
        rintro ⟨i', rfl⟩
        rw [(hb i').1] at w344415
        exact hs1.1 (by rw [w344415])
      exact IntermediateField.subset_adjoin _ _ ⟨⟨s, w874173⟩, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨s, hs⟩, rfl⟩
  have w346044 : Cardinal.mk {s // s ∉ Set.range b} + l.length = Fintype.card σ := by
    rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Set.card_range_of_injective w880015, Fintype.card_fin]
    have : l.length ≤ Fintype.card σ := by
      simpa using Fintype.card_le_of_injective b w880015
    norm_cast
    omega
  have w203289 : Algebra.trdeg κ ψ.fieldRange ≤ Algebra.trdeg κ (v949032 v) :=
    trdeg_le_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have w392273 : Algebra.trdeg κ (v949032 v) ≤ l.length := by
    have := w015297 v
    rw [ht] at this
    push_cast at this
    exact Cardinal.add_one_le_add_one_iff.1 this
  have hcard : Algebra.trdeg κ ψ.fieldRange + Cardinal.mk {s // s ∉ Set.range b} ≤ Cardinal.mk σ := by
    rw [Cardinal.mk_fintype σ, ← w346044, add_comm (Cardinal.mk _)]
    gcongr
    exact w203289.trans w392273
  obtain ⟨hind, heq⟩ := w906501 ψ.fieldRange _ _ (w223536 lam w hi) hmem hcard
  exact ⟨hrel, hind, by rw [heq, Cardinal.mk_fintype]⟩

theorem w050324 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) (a : M) :
    a ∈ w770264 w ↔ w.w961495 a 0 := by
  rw [w.w000389]; exact Valuation.mem_valuationSubring_iff _ _

theorem w780235 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) (a : w770264 w) :
    v040221 w (a : M) = IsLocalRing.residue (w770264 w) a := by
  simp [v040221, a.2]

theorem w037717 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) {a b : M}
    (ha : w.w961495 a 0) (hb : w.w961495 b 0) : v040221 w (a + b) = v040221 w a + v040221 w b := by
  have ha' := (w050324 w a).2 ha
  have hb' := (w050324 w b).2 hb
  have := w780235 w (⟨a, ha'⟩ + ⟨b, hb'⟩)
  rw [map_add, ← w780235 w ⟨a, ha'⟩, ← w780235 w ⟨b, hb'⟩] at this
  simpa using this

theorem w257138 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) {a b : M}
    (ha : w.w961495 a 0) (hb : w.w961495 b 0) : v040221 w (a * b) = v040221 w a * v040221 w b := by
  have ha' := (w050324 w a).2 ha
  have hb' := (w050324 w b).2 hb
  have := w780235 w (⟨a, ha'⟩ * ⟨b, hb'⟩)
  rw [map_mul, ← w780235 w ⟨a, ha'⟩, ← w780235 w ⟨b, hb'⟩] at this
  simpa using this

theorem w911998 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) (c : E) :
    v040221 w (algebraMap E M c) = algebraMap E (v949032 w) c := by
  rw [w780235 w ⟨algebraMap E M c, w509576 w c⟩]; rfl

theorem w103259 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) {a : M}
    (ha : w.w961495 a 0) : v040221 w a = 0 ↔ w.w961495 a 1 := by
  have ha' := (w050324 w a).2 ha
  rw [w780235 w ⟨a, ha'⟩, IsLocalRing.residue_eq_zero_iff, w.w263539]
  exact Valuation.mem_maximalIdeal_iff (v := w.val)

theorem w446520 {E M τ : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) (s : Finset τ)
    (f : τ → M) (hf : ∀ i ∈ s, w.w961495 (f i) 0) : v040221 w (∑ i ∈ s, f i) = ∑ i ∈ s, v040221 w (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using w780235 w 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, w037717 w (hf i (by simp))
      (w877358.w961495.v078602 fun j hj => hf j (by simp [hj])), ih fun j hj => hf j (by simp [hj])]

theorem w367125 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) {t : M}
    (ht : w.w961495 t 0) (p : Polynomial E) : w.w961495 (Polynomial.aeval t p) 0 := by
  induction p using Polynomial.induction_on with
  | C a => simpa using w.w133803 a
  | add p q hp hq => simpa using hp.add hq
  | monomial n a h =>
    have := h.mul ht
    simpa [pow_succ, mul_assoc] using this

theorem w444398 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) {t : M}
    (ht : w.w961495 t 1) (p : Polynomial E) : v040221 w (Polynomial.aeval t p) = algebraMap E (v949032 w) (p.coeff 0) := by
  have w846707 : w.w961495 t 0 := ht.mono (by norm_num)
  have hp : Polynomial.aeval t p = t * Polynomial.aeval t p.divX + algebraMap E M (p.coeff 0) := by
    calc Polynomial.aeval t p = Polynomial.aeval t (Polynomial.X * p.divX + Polynomial.C (p.coeff 0)) := by
          rw [Polynomial.X_mul_divX_add]
      _ = _ := by rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have h1 : w.w961495 (t * Polynomial.aeval t p.divX) 1 := by
    simpa using ht.mul (w367125 w w846707 p.divX)
  rw [hp, w037717 w (h1.mono (by norm_num)) (w.w133803 _),
    (w103259 w (h1.mono (by norm_num))).2 h1, zero_add, w911998]

theorem w776727 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) :
    Transcendental E w.w405995 := by
  intro halg
  have w455385 : w.w405995⁻¹ ∈ IntermediateField.adjoin E {w.w405995} :=
    inv_mem (IntermediateField.mem_adjoin_simple_self E w.w405995)
  have hmem : w.w405995⁻¹ ∈ (IntermediateField.adjoin E {w.w405995}).toSubalgebra := w455385
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h0 : w.w961495 w.w405995 0 := (w.v364476 w.w366030).2 (by simp)
  have := w367125 w h0 p
  rw [show Polynomial.aeval w.w405995 p = w.w405995⁻¹ from hp, w.v364476 (inv_ne_zero w.w366030)] at this
  simp at this

theorem w022954 {E : Type} [Field E] (p : Polynomial E) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : Polynomial E), p = Polynomial.X ^ n * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, q, by simpa using hq, ?_⟩
  intro h
  exact hnd (by simpa using Polynomial.X_dvd_iff.2 h)

theorem w184016 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) (q : Polynomial E)
    (hq : q.coeff 0 ≠ 0) : Polynomial.aeval w.w405995 q ≠ 0 ∧ w.v121985 (Polynomial.aeval w.w405995 q) = 0 ∧
      v040221 w (Polynomial.aeval w.w405995 q) = algebraMap E (v949032 w) (q.coeff 0) := by
  have ht : w.w961495 w.w405995 1 := (w.v364476 w.w366030).2 (by simp)
  have hr := w444398 w ht q
  have w713276 : algebraMap E (v949032 w) (q.coeff 0) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap E (v949032 w)).injective]; exact hq
  have h0 := w367125 w (ht.mono (by norm_num)) q
  have h1 : ¬ w.w961495 (Polynomial.aeval w.w405995 q) 1 := by
    rw [← w103259 w h0, hr]; exact w713276
  have hz : Polynomial.aeval w.w405995 q ≠ 0 := fun e => h1 (by rw [e]; exact w.w874764 1)
  refine ⟨hz, ?_, hr⟩
  rw [w.v364476 hz] at h0 h1
  omega

theorem w708511 {E M : Type} [Field E] [Field M] [Algebra E M] (w : w877358 E M) {z : M}
    (hz : z ∈ IntermediateField.adjoin E {w.w405995}) (h0 : w.w961495 z 0) : ∃ c : E, v040221 w z = algebraMap E (v949032 w) c := by
  have w270027 : v040221 w 0 = 0 := by simpa using w780235 w 0
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E _).1 hz
  by_cases hs : s = 0
  · exact ⟨0, by simp [hs, w270027]⟩
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr, w270027]⟩
  obtain ⟨a, r1, rfl, hr1⟩ := w022954 r hr
  obtain ⟨b, s1, rfl, hs1⟩ := w022954 s hs
  simp only [map_mul, map_pow, Polynomial.aeval_X] at h0 ⊢
  obtain ⟨hR, w981542, w599816⟩ := w184016 w r1 hr1
  obtain ⟨hS, hSo, w612204⟩ := w184016 w s1 hs1
  set t := w.w405995
  set R := Polynomial.aeval t r1
  set S := Polynomial.aeval t s1
  have ht : t ≠ 0 := w.w366030
  have hto : w.v121985 t = 1 := w.w732602
  have hnum : t ^ a * R ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) hR
  have hden : t ^ b * S ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) hS
  have w472461 : w.v121985 (t ^ a * R / (t ^ b * S)) = (a : ℤ) - b := by
    rw [w.w620740 hnum hden, w.v232594 (pow_ne_zero _ ht) hR, w.v232594 (pow_ne_zero _ ht) hS, w.v182947,
      w.v182947, hto, w981542, hSo]; ring
  have w333658 : t ^ a * R / (t ^ b * S) ≠ 0 := div_ne_zero hnum hden
  have w112245 := (w.v364476 w333658).1 h0
  rw [w472461] at w112245
  rcases Nat.lt_or_ge b a with hab | hab
  · refine ⟨0, ?_⟩
    rw [map_zero, w103259 w h0, w.v364476 w333658, w472461]
    omega
  · have hab' : a = b := by omega
    subst hab'
    have hq : t ^ a * R / (t ^ a * S) = R / S := by
      rw [mul_div_mul_left _ _ (pow_ne_zero _ ht)]
    rw [hq] at h0 ⊢
    refine ⟨r1.coeff 0 / s1.coeff 0, ?_⟩
    have hS0 : w.w961495 S 0 := (w.v364476 hS).2 (by omega)
    have hmul := w257138     w h0 hS0
    rw [div_mul_cancel₀ _ hS, w599816, w612204] at hmul
    have w713276 : algebraMap E (v949032 w) (s1.coeff 0) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap E (v949032 w)).injective]; exact hs1
    rw [map_div₀, hmul, mul_div_cancel_right₀ _ w713276]

theorem w146036 {E M τ : Type} [Field E] [Field M] [Algebra E M] [Fintype τ] (w : w877358 E M)
    (u : τ → M) (hu : ∀ i, w.w961495 (u i) 0) (hli : LinearIndependent E fun i => v040221 w (u i)) :
    LinearIndependent (IntermediateField.adjoin E {w.w405995}) u := by
  have w270027 : v040221 w 0 = 0 := by simpa using w780235 w 0
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra w713276
  push Not at w713276
  obtain ⟨i0, w802658⟩ := w713276
  set S := Finset.univ.filter fun i => g i ≠ 0
  have w901280 : S.Nonempty := ⟨i0, by simp [S, w802658]⟩
  obtain ⟨w674330, w537066, w159613⟩ := S.exists_min_image (fun i => w.v121985 (g i : M)) w901280
  have hg1 : (g w674330 : M) ≠ 0 := by
    have := (Finset.mem_filter.1 w537066).2
    exact fun e => this (Subtype.ext e)
  set d : τ → M := fun i => (g i : M) / (g w674330 : M)
  have hd_mem : ∀ i, d i ∈ IntermediateField.adjoin E {w.w405995} := fun i => div_mem (g i).2 (g w674330).2
  have w579870 : ∀ i, w.w961495 (d i) 0 := by
    intro i
    by_cases hgi : (g i : M) = 0
    · simp [d, hgi]
    · have w778600 : g i ≠ 0 := fun e => hgi (by simp [e])
      rw [w.v364476 (div_ne_zero hgi hg1), w.w620740 hgi hg1]
      have := w159613 i (by simp [S, w778600])
      omega
  have hg' : ∑ i, (g i : M) * u i = 0 := by
    simpa [Algebra.smul_def] using hg
  have hsum : ∑ i, d i * u i = 0 := by
    calc ∑ i, d i * u i = (∑ i, (g i : M) * u i) / (g w674330 : M) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by simp only [d]; ring
      _ = 0 := by rw [hg', zero_div]
  choose c hc using fun i => w708511 w (hd_mem i) (w579870 i)
  have hr := w446520 w Finset.univ (fun i => d i * u i) (fun i _ => by
    simpa using (w579870 i).mul (hu i))
  rw [hsum, w270027] at hr
  have w418967 : ∑ i, c i • v040221 w (u i) = 0 := by
    rw [hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← hc i, w257138 w (w579870 i) (hu i)]
  have hc1 := Fintype.linearIndependent_iff.1 hli c w418967 w674330
  have w110546 : d w674330 = algebraMap E M 1 := by simp [d, div_self hg1]
  have := hc w674330
  rw [w110546, w911998, hc1, map_one, map_zero] at this
  exact one_ne_zero this

theorem w214423 {E M : Type} [Field E] [Field M] [Algebra E M] [Algebra.EssFiniteType E M]
    (w592256 : Algebra.trdeg E M = 1) (w : w877358 E M) : Module.Finite E (v949032 w) := by
  have w802162 : IsTranscendenceBasis E (fun _ : Unit => w.w405995) := by
    apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
    · exact algebraicIndependent_unique_type_iff.2 (w776727 w)
    · rw [w592256]; simp
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin E {w.w405995}) M := by
    have := w802162.isAlgebraic_field
    rwa [Set.range_const] at this
  have : Algebra.EssFiniteType (IntermediateField.adjoin E {w.w405995}) M :=
    Algebra.EssFiniteType.of_comp E _ M
  have : Module.Finite (IntermediateField.adjoin E {w.w405995}) M := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hle : Module.rank E (v949032 w) ≤ Module.finrank (IntermediateField.adjoin E {w.w405995}) M := by
    apply rank_le
    intro s hs
    have hsurj : ∀ r : v949032 w, ∃ a : w770264 w, IsLocalRing.residue (w770264 w) a = r := fun r =>
      IsLocalRing.residue_surjective r
    choose lift hlift using hsurj
    have hu : ∀ i : s, w.w961495 (lift i : M) 0 := fun i => (w050324 w _).1 (lift i).2
    have w418967 : (fun i : s => v040221 w (lift i : M)) = fun i : s => (i : v949032 w) := by
      ext i; rw [w780235, hlift]
    have hli := w146036 w (fun i : s => (lift i : M)) hu (by rw [w418967]; exact hs)
    have := hli.fintype_card_le_finrank
    simpa using this
  exact Module.rank_lt_aleph0_iff.1 (hle.trans_lt Cardinal.natCast_lt_aleph0)

theorem w984074 {π : σ → Fin l.length} (hl : ∀ c ∈ l, w089809 c) (hx : v954533 l π x) (v : w877358 κ Φ)
    (M : Type) [Field M] [Algebra κ M] (ψ : v949032 v →ₐ[κ] M) (lm : σ → M)
    (hrel : ∀ i, ∑ s with π s = i, lm s * ψ (v040221 v (x s * v.w405995 ^ v798554 v (l.get i))) = 0)
    (hgen : Subfield.closure (Set.range ψ ∪ Set.range lm) = ⊤)
    (w451480 : Algebra.trdeg ψ.toRingHom.fieldRange M + l.length = Fintype.card σ)
    (w592256 : Algebra.trdeg κ (v949032 v) = l.length) :
    wt l v = Module.finrank (adjoin κ (Set.range lm)) M := by
  have hlen : (l.map (w564173 v)).length = l.length := List.length_map _
  let π' : σ → Fin (l.map (w564173 v)).length := fun s => Fin.cast hlen.symm (π s)
  let x' : σ → v949032 v := fun s => v040221 v (x s * v.w405995 ^ v798554 v (l.get (π s)))
  have hπ' : ∀ s i, π' s = i ↔ π s = Fin.cast hlen i := by
    intro s i
    constructor
    · rintro rfl; ext; simp [π']
    · intro h; ext; simp [π', h]
  have hL : v954533 (l.map (w564173 v)) π' x' := by
    intro i
    have w515234 : (l.map (w564173 v)).get i = w564173 v (l.get (Fin.cast hlen i)) := by
      simp [List.get_eq_getElem]
    rw [w515234, w564173, Finset.coe_image, ← hx (Fin.cast hlen i), Set.image_image]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := (hπ' s i).1 hs
      exact ⟨s, hs', by simp [x', hs']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (hπ' s i).2 hs, by simp [x', hs]⟩
  have hS : w897359 ψ.toRingHom π' x' lm := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [← hrel (Fin.cast hlen i)]
      refine Finset.sum_congr (by ext s; simp [hπ' s i]) fun s hs => ?_
      have hs' : π s = Fin.cast hlen i := by simpa using hs
      simp [x', hs']
    · simpa using hgen
    · simpa [hlen] using w451480
  have hl' : ∀ c ∈ l.map (w564173 v), w089809 c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact w008988 v (hl a ha)
  have ht' : Algebra.trdeg κ (v949032 v) = (l.map (w564173 v)).length := by rw [hlen]; exact w592256
  exact w123373 (j := ψ) hl' ht' hL hS

theorem w897359.v485645 {π : σ → Fin l.length} (hl : ∀ c ∈ l, w089809 c) (hx : v954533 l π x) (h : w897359 j.toRingHom π x lam)
    (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) (hi : AlgebraicIndependent κ lam) (w : w877358 (adjoin κ (Set.range lam)) L)
    (hw : ∃ a, w.v121985 (j a) ≠ 0) : ∃ v : w877358 κ Φ, wt l v ≠ 0 ∧ (∀ a, w.v121985 (j a) = v.v121985 a) ∧
      ∀ w' : w877358 (adjoin κ (Set.range lam)) L, (∀ a, w'.v121985 (j a) = v.v121985 a) → w' = w := by
  classical
  obtain ⟨w494919, -, w909316⟩ := h.w129178
  have w177318 : Algebra.trdeg (adjoin κ (Set.range lam)) L = 1 := by
    have h1 := w909316.1 hi
    rw [ht, Fintype.card_fin] at h1
    push_cast at h1
    have h2 : Algebra.trdeg (adjoin κ (Set.range lam)) L + l.length = 1 + l.length := by rw [h1, add_comm]
    exact (Cardinal.add_nat_inj _).1 h2
  have := w494919
  have hfin := w214423 w177318 w
  have hfd := w396295 lam w hfin
  obtain ⟨v, e, hL⟩ := w243721 j (w647388 w) hw
  obtain ⟨ψ, hψ⟩ := w802534 j hL
  have w055743 : ∀ i : Fin l.length, ∃ s, π s = i ∧ x s ≠ 0 ∧ v.v121985 (x s) = -v798554 v (l.get i) := by
    intro i
    obtain ⟨y, hy, hy0, hyo⟩ := w735181 v (hl _ (List.get_mem l i))
    have hy' : y ∈ x '' {s | π s = i} := by rw [hx i]; exact hy
    obtain ⟨s, hs, rfl⟩ := hy'
    exact ⟨s, hs, hy0, hyo⟩
  choose b hb using w055743
  obtain ⟨-, -, hμg⟩ := (w140555 b fun i => ⟨(hb i).1, (hb i).2.1⟩).1 h
  obtain ⟨hrel, hind, w810971⟩ := w975662 hx h ht hi w v e hL ψ hψ b hb
  have hG : v878938 j (fun s : {s // s ∉ Set.range b} => lam s) (w647388 w) v e ψ :=
    ⟨hL, hψ, fun s => w662637 w (subset_adjoin _ _ ⟨s, rfl⟩), hind⟩
  obtain ⟨he, w005232, -, huniq⟩ := v878938.spec hμg hG
  subst he
  have hτ : Cardinal.mk {s // s ∉ Set.range b} = (Fintype.card {s // s ∉ Set.range b} : ℕ) := Cardinal.mk_fintype _
  have w399561 : Algebra.trdeg κ ψ.fieldRange ≤ Algebra.trdeg κ (v949032 v) :=
    trdeg_le_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have w400025 : Algebra.trdeg κ (v949032 v) ≤ Algebra.trdeg κ ψ.fieldRange :=
    trdeg_le_of_injective ψ.rangeRestrict (RingHom.injective ψ.rangeRestrict.toRingHom)
  have hF : Algebra.trdeg κ ψ.fieldRange = l.length := by
    have h3 := w015297 v
    rw [ht] at h3
    push_cast at h3
    have h4 := Cardinal.add_one_le_add_one_iff.1 h3
    have w346044 : Cardinal.mk {s // s ∉ Set.range b} + l.length = Fintype.card σ := by
      have w880015 : Function.Injective b := fun i i' e' => by rw [← (hb i).1, ← (hb i').1, e']
      rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Set.card_range_of_injective w880015, Fintype.card_fin]
      have : l.length ≤ Fintype.card σ := by simpa using Fintype.card_le_of_injective b w880015
      norm_cast
      omega
    have h5 : Algebra.trdeg κ ψ.fieldRange + (Fintype.card {s // s ∉ Set.range b} : ℕ) =
        (l.length : Cardinal) + (Fintype.card {s // s ∉ Set.range b} : ℕ) := by
      rw [← hτ, w810971, ← w346044, add_comm]
    exact (Cardinal.add_nat_inj _).1 h5
  have w430228 : Algebra.trdeg κ (v949032 v) = l.length := le_antisymm (w400025.trans hF.le) (hF ▸ w399561)
  have w728969 : Subfield.closure (Set.range ψ ∪ Set.range fun s => v040221 (w647388 w) (lam s)) = ⊤ := by
    rw [eq_top_iff, ← w005232]
    apply Subfield.closure_mono
    apply Set.union_subset_union_right
    rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  have w451480 : Algebra.trdeg ψ.toRingHom.fieldRange (v949032 (w647388 w)) + l.length = Fintype.card σ := by
    rw [w867929 ψ.toRingHom (fun s : {s // s ∉ Set.range b} => v040221 (w647388 w) (lam s))
      ((w209188 ψ _).1 hind) w005232, ← w810971, hF, add_comm]
  have hwt := w984074 hl hx v (v949032 (w647388 w)) ψ
    (fun s => v040221 (w647388 w) (lam s)) hrel w728969 w451480 w430228
  refine ⟨v, ?_, fun a => ?_, fun w' hw' => ?_⟩
  · rw [hwt]
    exact (Module.finrank_pos).ne'
  · have w911673 := hL.2 a
    rw [Nat.cast_one, one_mul] at w911673
    exact w911673
  · have hL' : w070328 j (w647388 w') v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact hw' a⟩
    obtain ⟨ψ', hψ'⟩ := w802534 j hL'
    obtain ⟨-, w105903, -⟩ := w975662 hx h ht hi w' v 1 hL' ψ' hψ' b hb
    have hG' : v878938 j (fun s : {s // s ∉ Set.range b} => lam s) (w647388 w') v 1 ψ' :=
      ⟨hL', hψ', fun s => w662637 w' (subset_adjoin _ _ ⟨s, rfl⟩), w105903⟩
    have h7 := huniq _ _ _ hG'
    have w376869 : (w647388 w').val = (w647388 w).val := congrArg w877358.val h7
    exact w877358.ext w376869
theorem w538827 (A B τ' : Type) [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B] (φ : A →+* B)
    (hφ : ∀ r : κ, φ (algebraMap κ A r) = algebraMap κ B r) (f : τ' → A) (P : MvPolynomial τ' κ) :
    φ (aeval f P) = aeval (fun s => φ (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

theorem w761069 (τ' : Type) (j' : Φ →+* L) (μ : τ' → L) (hμ : AlgebraicIndependent j'.fieldRange μ)
    (p : MvPolynomial τ' Φ) (hp : eval₂ j' μ p = 0) : p = 0 := by
  have h1 : eval₂ j' μ p = aeval μ (map j'.rangeRestrictField p) := by
    rw [aeval_def, eval₂_map]; rfl
  apply map_injective _ j'.rangeRestrictField.injective
  rw [map_zero]
  exact hμ.eq_zero_of_aeval_eq_zero _ (h1 ▸ hp)

theorem w898341 (y : σ → Φ) (hy : ∀ s t, IsAlgebraic κ (y s / y t)) : v159054 κ (v343061 y) = 0 := by
  unfold v159054
  rw [trdeg_eq_zero_iff]
  apply IntermediateField.isAlgebraic_adjoin
  rintro _ ⟨s, t, rfl⟩
  exact (hy s t).isIntegral

theorem w405261 (w277002 : σ) (c : {s // s ≠ w277002} → Φ) (P : MvPolynomial σ κ) (hP : P ≠ 0)
    (h : ∀ a : σ → κ, aeval (fun s => if s = w277002 then ∑ t, c t * algebraMap κ Φ (a t) else algebraMap κ Φ (a s)) P = 0)
    (t : {s // s ≠ w277002}) : IsAlgebraic κ (c t) := by
  set e : σ → κ := fun s => if s = t.1 then 1 else 0 with he
  have w000881 : ∀ (w : σ → κ) (Q : MvPolynomial σ κ), eval w Q = aeval w Q := fun w Q => by
    rw [aeval_eq_eval₂Hom]; rfl
  have hS : ∀ w : σ → κ, eval w (aeval (fun s => X s + C (e s)) P) = eval (w + e) P := by
    intro w
    rw [w538827 _ _ _ (eval w) (by intro r; simp) _ P, w000881]
    have w990265 : (fun s => eval w (X s + C (e s))) = w + e := by
      funext s
      simp
    rw [w990265]
  have hw : ∃ w : σ → κ, eval w P ≠ 0 ∧ eval (w + e) P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : P * aeval (fun s => X s + C (e s)) P = 0 := by
      apply MvPolynomial.funext
      intro w
      rw [map_mul, hS, map_zero]
      by_cases h1 : eval w P = 0
      · rw [h1, zero_mul]
      · rw [hcon w h1, mul_zero]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hP h1
    · apply hP
      apply MvPolynomial.funext
      intro w
      have := hS (w - e)
      rw [h1, map_zero, sub_add_cancel] at this
      rw [← this, map_zero]
  obtain ⟨w, hw1, w503105⟩ := hw
  have key : ∀ a : σ → κ, eval a P ≠ 0 → IsAlgebraic κ (∑ t, c t * algebraMap κ Φ (a t)) := by
    intro a ha
    refine ⟨aeval (fun s => if s = w277002 then Polynomial.X else Polynomial.C (a s)) P, ?_, ?_⟩
    · intro hg
      apply ha
      have := congrArg (Polynomial.eval (a w277002)) hg
      rw [Polynomial.eval_zero] at this
      rw [← this, w000881]
      rw [show Polynomial.eval (a w277002) = (Polynomial.evalRingHom (a w277002) : Polynomial κ → κ) from rfl,
        w538827 _ _ _ (Polynomial.evalRingHom (a w277002)) (by intro r; simp) _ P]
      refine congrArg (fun f : σ → _ => aeval f P) ?_
      funext s
      by_cases hs : s = w277002
      · subst hs; simp
      · simp [hs]
    · rw [← h a]
      have hc := w538827 _ _ _ (Polynomial.aeval (∑ t, c t * algebraMap κ Φ (a t))).toRingHom
        (by intro r; simp) (fun s => if s = w277002 then Polynomial.X else Polynomial.C (a s)) P
      refine hc.trans ?_
      refine congrArg (fun f : σ → _ => aeval f P) ?_
      funext s
      by_cases hs : s = w277002
      · simp [hs]
      · simp [hs]
  have h1 := key w hw1
  have h2 := key (w + e) w503105
  have w240005 : ∑ s : {s // s ≠ w277002}, c s * algebraMap κ Φ (e s) = c t := by
    rw [Finset.sum_eq_single t]
    · simp [he]
    · intro b _ hb
      have hbt : b.1 ≠ t.1 := fun hh => hb (Subtype.ext hh)
      simp [he, hbt]
    · simp
  have hsum : ∑ s : {s // s ≠ w277002}, c s * algebraMap κ Φ ((w + e) s) =
      ∑ s : {s // s ≠ w277002}, c s * algebraMap κ Φ (w s) + c t := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, w240005]
  have hm := sub_mem (mem_algebraicClosure_iff.2 h2) (mem_algebraicClosure_iff.2 h1)
  rw [hsum, add_sub_cancel_left] at hm
  exact mem_algebraicClosure_iff.1 hm

theorem w897359.v255836 [Unique ι] (h : w897359 j.toRingHom π x lam) (hx : v159054 κ (v343061 x) ≠ 0) : AlgebraicIndependent κ lam := by
  by_cases hx0 : ∃ w277002, x w277002 ≠ 0
  swap
  · push Not at hx0
    exfalso
    apply hx
    apply w898341
    intro s t
    rw [hx0 s, zero_div]
    exact isAlgebraic_zero
  obtain ⟨w277002, w055743⟩ := hx0
  obtain ⟨hrel, hind, -⟩ := (w140555 (j := j.toRingHom) (lam := lam) (fun _ : ι => w277002)
    (fun i => ⟨Subsingleton.elim _ _, w055743⟩)).1 h
  let f : {s // s ≠ w277002} → {s // s ∉ Set.range (fun _ : ι => w277002)} :=
    fun s => ⟨s.1, by rintro ⟨i, hi⟩; exact s.2 hi.symm⟩
  have hμ : AlgebraicIndependent j.toRingHom.fieldRange (fun s : {s // s ≠ w277002} => lam s) :=
    hind.comp f (by
      intro a b hab
      have w573381 := congrArg Subtype.val hab
      exact Subtype.ext w573381)
  let c : {s // s ≠ w277002} → Φ := fun s => -x s / x w277002
  have w246939 : j (x w277002) ≠ 0 := (map_ne_zero j).2 w055743
  have w881007 : lam w277002 = ∑ t : {s // s ≠ w277002}, lam t * j (c t) := by
    have h0 := hrel default
    rw [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim _ _),
      Fintype.sum_eq_add_sum_subtype_ne _ w277002] at h0
    apply mul_right_cancel₀ w246939
    rw [Finset.sum_mul]
    have w220495 : ∀ t : {s // s ≠ w277002}, lam t * j (c t) * j (x w277002) = -(lam t * j (x t)) := by
      intro t
      rw [mul_assoc, ← map_mul]
      simp only [c, div_mul_cancel₀ _ w055743, map_neg, mul_neg]
    simp only [w220495, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h0
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  let ρ : σ → MvPolynomial {s // s ≠ w277002} Φ := fun s => if hs : s = w277002 then ∑ t, C (c t) * X t else X ⟨s, hs⟩
  have w579418 : aeval ρ P = 0 := by
    apply w761069 _ j.toRingHom (fun s : {s // s ≠ w277002} => lam s) hμ
    have hc := w538827 _ _ _ (eval₂Hom j.toRingHom (fun s : {s // s ≠ w277002} => lam s))
      (by intro r; simp) ρ P
    have w990265 : (fun s => eval₂Hom j.toRingHom (fun s : {s // s ≠ w277002} => lam s) (ρ s)) = lam := by
      funext s
      by_cases hs : s = w277002
      · subst hs
        rw [w881007]
        simp [ρ, mul_comm]
      · simp [ρ, hs]
    rw [w990265] at hc
    change eval₂Hom j.toRingHom (fun s : {s // s ≠ w277002} => lam s) (aeval ρ P) = 0
    rw [hc]
    exact hP
  have halg : ∀ t, IsAlgebraic κ (c t) := fun t => w405261 w277002 c P hP0 (fun a => by
      have h2 := congrArg (eval (fun t : {s // s ≠ w277002} => algebraMap κ Φ (a t))) w579418
      rw [map_zero, w538827 _ _ _ (eval (fun t : {s // s ≠ w277002} => algebraMap κ Φ (a t)))
        (by intro r; simp) ρ P] at h2
      have w719332 : (fun s => if s = w277002 then ∑ t, c t * algebraMap κ Φ (a t) else algebraMap κ Φ (a s)) =
          (fun s => eval (fun t : {s // s ≠ w277002} => algebraMap κ Φ (a t)) (ρ s)) := by
        funext s
        by_cases hs : s = w277002
        · simp [ρ, hs]
        · simp [ρ, hs]
      rw [w719332]
      exact h2) t
  apply hx
  apply w898341
  have hr : ∀ s, x s / x w277002 ∈ algebraicClosure κ Φ := by
    intro s
    by_cases hs : s = w277002
    · rw [hs, div_self w055743]
      exact one_mem _
    · have hm := neg_mem (mem_algebraicClosure_iff.2 (halg ⟨s, hs⟩))
      simpa [c, neg_div] using hm
  intro s t
  rw [← mem_algebraicClosure_iff]
  have hm := div_mem (hr s) (hr t)
  rwa [div_div_div_cancel_right₀ w055743] at hm
theorem w897359.w217331 (h : w897359 j.toRingHom π x lam) (hx : ∀ i, ∃ s, π s = i ∧ x s ≠ 0) {a : Finset Φ}
    (ha : v159054 κ (w746121 a) = Algebra.trdeg κ Φ) :
    v159054 (adjoin κ (Set.range lam)) (w746121 (a.image j)) = Algebra.trdeg (adjoin κ (Set.range lam)) L := by
  set F : IntermediateField κ Φ := adjoin κ (w746121 a) with hF
  have hfin : (w746121 a).Finite := by
    have : w746121 a = (fun p : a × a => (p.1 : Φ) / p.2) '' Set.univ := by
      ext q; simp [w746121, v343061, eq_comm]
    rw [this]; exact Set.toFinite _
  have : Algebra.EssFiniteType κ F := IntermediateField.essFiniteType_iff.mpr ⟨hfin.toFinset, by simp [hF]⟩
  have hlt : Algebra.trdeg κ F < Cardinal.aleph0 := trdeg_lt_aleph0 κ F
  have w081924 := trdeg_add_eq κ F (A := Φ)
  have ha' : Algebra.trdeg κ F = Algebra.trdeg κ Φ := ha
  have h0 : Algebra.trdeg F Φ = 0 := by
    rw [ha'] at w081924 hlt
    exact Cardinal.eq_of_add_eq_add_left (by rw [add_zero]; exact w081924) hlt
  have w647383 : Algebra.IsAlgebraic F Φ := trdeg_eq_zero_iff.mp h0
  set K := adjoin κ (Set.range lam) with hK
  set M : IntermediateField K L := adjoin K (w746121 (a.image j)) with hM
  have hsub : j '' w746121 a ⊆ (M.restrictScalars κ : Set L) := by
    rintro _ ⟨q, ⟨u, v, rfl⟩, rfl⟩
    rw [IntermediateField.coe_restrictScalars]
    apply subset_adjoin
    refine ⟨⟨j u, Finset.mem_image_of_mem _ u.2⟩, ⟨j v, Finset.mem_image_of_mem _ v.2⟩, ?_⟩
    simp
  have w123259 : ∀ y : F, j y ∈ M := by
    intro y
    have hle : F.map j ≤ M.restrictScalars κ := by
      rw [hF, IntermediateField.adjoin_map]; exact IntermediateField.adjoin_le_iff.mpr hsub
    have h1 : j y ∈ F.map j := ⟨y, y.2, rfl⟩
    exact (IntermediateField.mem_restrictScalars _).mp (hle h1)
  let g : F →+* M := ((j : Φ →+* L).comp (algebraMap F Φ)).codRestrict M w123259
  have hg : (algebraMap M L).comp g = (j : Φ →+* L).comp (algebraMap F Φ) := by ext; rfl
  have w538382 : Algebra.IsAlgebraic M L := by
    have key : Subfield.closure (Set.range j ∪ Set.range lam) ≤ (algebraicClosure M L).toSubfield := by
      rw [Subfield.closure_le]
      rintro z (⟨φ, rfl⟩ | ⟨s, rfl⟩)
      · obtain ⟨p, hp0, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) φ)
        show j φ ∈ algebraicClosure M L
        rw [mem_algebraicClosure_iff]
        refine ⟨p.map g, (Polynomial.map_ne_zero_iff g.injective).mpr hp0, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hg]
        show Polynomial.eval₂ ((j : Φ →+* L).comp (algebraMap F Φ)) ((j : Φ →+* L) φ) p = 0
        rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp, map_zero]
      · show lam s ∈ algebraicClosure M L
        have hs : lam s ∈ M := by
          have : (lam s) = algebraMap K L ⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩ := rfl
          rw [this]; exact M.algebraMap_mem _
        rw [mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨lam s, hs⟩ : M)
    have hgen : Subfield.closure (Set.range j ∪ Set.range lam) = ⊤ := h.gen
    rw [hgen] at key
    exact ⟨fun z => by
      have := key (Subfield.mem_top z)
      exact mem_algebraicClosure_iff.mp this⟩
  have : FaithfulSMul K M := (faithfulSMul_iff_algebraMap_injective K M).mpr (algebraMap K M).injective
  have : FaithfulSMul M L := (faithfulSMul_iff_algebraMap_injective M L).mpr (algebraMap M L).injective
  have w268208 := trdeg_add_eq K M (A := L)
  rw [trdeg_eq_zero_iff.mpr w538382, add_zero] at w268208
  exact w268208
theorem w958760 (S : Set ℕ) (h : sSup S ≠ 0) : sSup S ∈ S := by
  by_cases hb : BddAbove S
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp at h
    · exact Nat.sSup_mem hS hb
  · exact absurd (Nat.sSup_of_not_bddAbove hb) h

theorem w748765 (hl : ∀ c ∈ l, w089809 c) (h : w204350 κ l ≠ 0) :
    FiniteDimensional κ (algebraicClosure κ Φ) ∧ Module.finrank κ (algebraicClosure κ Φ) ≤ w204350 κ l := by
  unfold w204350 at h ⊢
  split_ifs at h ⊢ with hc
  swap
  · exact absurd rfl h
  obtain ⟨ht, -⟩ := hc
  obtain ⟨L, _, _, j, lam, hs, hN⟩ := w958760 _ h
  rw [← hN] at h ⊢
  have hK : Module.Finite (adjoin κ (Set.range lam)) L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have hi : AlgebraicIndependent κ lam := by
    refine (w897359.w129178 hs).2.2.2 ?_
    rw [trdeg_eq_zero_iff.2 inferInstance, zero_add, ht]
    simp
  have hi' : AlgebraicIndependent (algebraicClosure κ L) lam := hi.algebraicClosure
  have key := w106862 (⊥ : IntermediateField κ L).toSubfield (algebraicClosure κ L).toSubfield
    (fun x hx => (bot_le : (⊥ : IntermediateField κ L) ≤ algebraicClosure κ L) hx) lam hi'
  have w005232 : Subfield.closure (((⊥ : IntermediateField κ L).toSubfield : Set L) ∪ Set.range lam) =
      (adjoin κ (Set.range lam)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]; rfl
  have hle : (adjoin κ (Set.range lam)).toSubfield ≤
      Subfield.closure (((algebraicClosure κ L).toSubfield : Set L) ∪ Set.range lam) := by
    rw [← w005232]
    exact Subfield.closure_mono (Set.union_subset_union_left _
      (fun x hx => (bot_le : (⊥ : IntermediateField κ L) ≤ algebraicClosure κ L) hx))
  rw [w005232] at key
  have hdvd := Subfield.relfinrank_dvd_finrank_top_of_le hle
  rw [key] at hdvd
  have hbot : (⊥ : IntermediateField κ L).toSubfield.relfinrank (algebraicClosure κ L).toSubfield =
      Module.finrank κ (algebraicClosure κ L) := IntermediateField.relfinrank_bot_left _
  rw [hbot] at hdvd
  change Module.finrank κ (algebraicClosure κ L) ∣ Module.finrank (adjoin κ (Set.range lam)) L at hdvd
  have w143865 : Module.finrank κ (algebraicClosure κ L) ≠ 0 := fun h0 => h (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  have : FiniteDimensional κ (algebraicClosure κ L) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero w143865)
  let f : algebraicClosure κ Φ →ₐ[κ] (algebraicClosure κ L).toSubalgebra :=
    (j.comp (algebraicClosure κ Φ).val).codRestrict (algebraicClosure κ L).toSubalgebra fun x =>
      mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 x.2).algHom j)
  have hf : Function.Injective f.toLinearMap := fun a b hab => RingHom.injective f.toRingHom hab
  have : FiniteDimensional κ (algebraicClosure κ L).toSubalgebra := this
  exact ⟨Module.Finite.of_injective f.toLinearMap hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd)⟩
theorem w153918 (A B : Type) [CommRing A] [CommRing B] [Algebra A Φ] [Algebra B Φ]
    (f : A →+* B) (hf : ∀ a, algebraMap B Φ (f a) = algebraMap A Φ a) (g : Φ) (hg : IsIntegral A g) :
    IsIntegral B g := by
  have := IsIntegral.map_of_comp_eq f (RingHom.id Φ) (RingHom.ext fun a => by simp [hf]) hg
  simpa using this

theorem w052343 (g : Φ) (hg : ∀ O : ValuationSubring Φ, Over κ O → g ∈ O) :
    g ∈ algebraicClosure κ Φ := by
  rw [mem_algebraicClosure_iff']
  have hmem : g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ Φ))) Φ).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hg V.1 (fun c => V.2 ⟨c, rfl⟩)
  have hI : IsIntegral (Subring.closure (Set.range (algebraMap κ Φ))) g := hmem
  have hsub : ∀ y ∈ Subring.closure (Set.range (algebraMap κ Φ)), y ∈ Algebra.adjoin κ (∅ : Set Φ) := by
    intro y hy
    exact (Subring.closure_le (t := (Algebra.adjoin κ (∅ : Set Φ)).toSubring)).mpr
      (by rintro _ ⟨c, rfl⟩; exact Subalgebra.algebraMap_mem _ c) hy
  let f : Subring.closure (Set.range (algebraMap κ Φ)) →+* Algebra.adjoin κ (∅ : Set Φ) :=
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have w513829 := w153918 _ _ f (fun _ => rfl) g hI
  haveI : Algebra.IsIntegral κ (Algebra.adjoin κ (∅ : Set Φ)) := Algebra.IsIntegral.adjoin (by simp)
  exact isIntegral_trans _ w513829

theorem w494374 (x : σ → Φ) (hx : ∃ s, x s ≠ 0) (P Q : MvPolynomial σ Φ)
    (hPQ : P = (∑ s, X s * C (x s)) * Q) (hP : ∀ α, P.coeff α ∈ Submodule.span κ (Set.range x))
    (α : σ →₀ ℕ) : Q.coeff α ∈ algebraicClosure κ Φ := by
  classical
  apply w052343
  intro O hO
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  have hc : ∀ s, ℓ.coeff (Finsupp.single s 1) = x s := by
    intro s
    rw [hℓ, coeff_sum, Finset.sum_eq_single s]
    · rw [mul_comm, coeff_C_mul]; simp
    · intro t _ w082701
      rw [mul_comm, coeff_C_mul, coeff_X', if_neg, mul_zero]
      intro h; exact w082701 ((Finsupp.single_left_inj one_ne_zero).mp h)
    · intro h; exact absurd (Finset.mem_univ s) h
  set M := ℓ.support.sup fun β => O.valuation (ℓ.coeff β) with hM
  have w755455 : ∀ s, O.valuation (x s) ≤ M := by
    intro s
    by_cases h0 : x s = 0
    · rw [h0, map_zero]; exact zero_le'
    · rw [← hc s]
      exact Finset.le_sup (f := fun β => O.valuation (ℓ.coeff β)) (mem_support_iff.mpr (by rw [hc s]; exact h0))
  have w646646 : M ≠ 0 := by
    obtain ⟨s, hs⟩ := hx
    intro h
    have := w755455 s
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hs this
  have w477261 : ∀ y ∈ Submodule.span κ (Set.range x), O.valuation y ≤ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨s, rfl⟩ := hy; exact w755455 s
    | zero => rw [map_zero]; exact zero_le'
    | add y z _ _ hy hz => exact O.valuation.map_add_le hy hz
    | smul c y _ hy =>
      rw [Algebra.smul_def, map_mul]
      calc O.valuation (algebraMap κ Φ c) * O.valuation y ≤ 1 * M :=
            mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO c)) hy
        _ = M := one_mul M
  have w551916 : (P.support.sup fun β => O.valuation (P.coeff β)) ≤ M :=
    Finset.sup_le fun β _ => w477261 _ (hP β)
  have hg := w728664 O ℓ Q
  rw [← hPQ] at hg
  rw [hg] at w551916
  have w146387 : (Q.support.sup fun β => O.valuation (Q.coeff β)) ≤ 1 := by
    have : M * (Q.support.sup fun β => O.valuation (Q.coeff β)) ≤ M * 1 := by rw [mul_one]; exact w551916
    calc (Q.support.sup fun β => O.valuation (Q.coeff β))
          = M⁻¹ * (M * Q.support.sup fun β => O.valuation (Q.coeff β)) := (inv_mul_cancel_left₀ w646646 _).symm
      _ ≤ M⁻¹ * (M * 1) := by gcongr
      _ = 1 := inv_mul_cancel_left₀ w646646 1
  rw [← O.valuation_le_one_iff]
  by_cases hα : α ∈ Q.support
  · exact (Finset.le_sup (f := fun β => O.valuation (Q.coeff β)) hα).trans w146387
  · rw [show Q.coeff α = 0 from by simpa [mem_support_iff] using hα, map_zero]; exact zero_le'

theorem w289748 (j : Φ →ₐ[κ] L) (x : σ → Φ) (lam : σ → L) (y : Φ)
    (hy : y ∈ Submodule.span κ (Set.range x)) :
    j y ∈ Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x)) := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨s, rfl⟩ := hy; exact Submodule.subset_span ⟨s, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [map_smul, ← algebraMap_smul (adjoin κ (Set.range lam)) c (j y)]
    exact Submodule.smul_mem _ _ hy

theorem w515947 {n : ℕ} (b : Fin n → Φ) (hb : LinearIndependent κ b)
    (r : Fin n → MvPolynomial σ κ) (h : ∑ i, C (b i) * map (algebraMap κ Φ) (r i) = 0) (i : Fin n) :
    r i = 0 := by
  refine MvPolynomial.ext _ _ fun α => ?_
  have h1 := congrArg (fun P => P.coeff α) h
  simp only [coeff_sum, coeff_C_mul, coeff_map] at h1
  have w860464 : ∑ x, b x * algebraMap κ Φ ((r x).coeff α) = 0 := by rw [h1]; simp
  have h2 : ∑ i, (r i).coeff α • b i = 0 := by
    rw [← w860464]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  simpa using Fintype.linearIndependent_iff.mp hb _ h2 i

theorem w907289 (lam : σ → L) (μ : σ → adjoin κ (Set.range lam))
    (hμ : ∀ s, (μ s : L) = lam s) (p : MvPolynomial σ κ) :
    ((aeval μ p : adjoin κ (Set.range lam)) : L) = aeval lam p := by
  have h1 := congrArg (fun φ : MvPolynomial σ κ →ₐ[κ] L => φ p) (comp_aeval μ (adjoin κ (Set.range lam)).val)
  simp only [AlgHom.comp_apply] at h1
  rw [show (fun i => (adjoin κ (Set.range lam)).val (μ i)) = lam from funext hμ] at h1
  exact h1

theorem w393576 (lam : σ → L) {n : ℕ} (c : Fin n → adjoin κ (Set.range lam)) :
    ∃ β : adjoin κ (Set.range lam), β ≠ 0 ∧ ∃ p : Fin n → MvPolynomial σ κ,
      ∀ i, ((β * c i : adjoin κ (Set.range lam)) : L) = aeval lam (p i) := by
  classical
  have h1 : ∀ i, ∃ r s : MvPolynomial σ κ, aeval lam s ≠ 0 ∧ (c i : L) * aeval lam s = aeval lam r := by
    intro i
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff κ lam (c i : L)).mp (c i).2
    by_cases hs : aeval lam s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs, div_zero, zero_mul, map_zero]
    · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩
  choose r s hs hrs using h1
  let w163516 : σ → adjoin κ (Set.range lam) := fun t => ⟨lam t, subset_adjoin κ _ ⟨t, rfl⟩⟩
  have e1 : ∀ p, ((aeval w163516 p : adjoin κ (Set.range lam)) : L) = aeval lam p :=
    w907289 lam w163516 (fun _ => rfl)
  refine ⟨∏ i, aeval w163516 (s i), ?_, fun i => r i * ∏ i' ∈ Finset.univ.erase i, s i', ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _ h
    apply hs i
    rw [← e1, h]; rfl
  · intro i
    simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, e1, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => aeval lam (s i')) (Finset.mem_univ i), ← hrs i]
    ring

theorem w362455 [Unique ι] (h : w897359 j.toRingHom π x lam) (hx : ∃ s, x s ≠ 0)
    [FiniteDimensional κ (algebraicClosure κ Φ)] {n : ℕ} (b : Fin n → Φ) (hb : LinearIndependent κ b)
    (hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x)) {m : ℕ} (p : Fin m → Fin n → MvPolynomial σ κ)
    (hc : ∀ g : Fin m → MvPolynomial σ κ, (∀ i, ∑ k, g k * p k i = 0) → ∀ k, g k = 0)
    (hf : ∀ k, ∑ i, aeval lam (p k i) * j (b i) = 0) : m ≤ Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  by_contra hm
  push_neg at hm
  set d := Module.finrank κ (algebraicClosure κ Φ) with hd
  let e := Module.finBasis κ (algebraicClosure κ Φ)
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  let P : Fin m → MvPolynomial σ Φ := fun k => ∑ i, C (b i) * map (algebraMap κ Φ) (p k i)
  have hPe : ∀ k, eval₂ j.toRingHom lam (P k) = 0 := by
    intro k
    simp only [P, eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
    have hj : j.toRingHom.comp (algebraMap κ Φ) = algebraMap κ L := j.comp_algebraMap
    rw [hj]
    simp only [← aeval_def]
    rw [← hf k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have w157548 : ∀ k, ℓ ∣ P k := fun k => (h.v569334 hx (P k)).mp (hPe k)
  choose Q hQ using w157548
  have w389260 : ∀ k α, (P k).coeff α ∈ Submodule.span κ (Set.range x) := by
    intro k α
    simp only [P, coeff_sum, coeff_C_mul, coeff_map]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hbx i)
  have w841147 : ∀ k α, (Q k).coeff α ∈ algebraicClosure κ Φ := fun k α =>
    w494374 x hx (P k) (Q k) (hQ k) (w389260 k) α
  let q : Fin m → Fin d → MvPolynomial σ κ := fun k t =>
    ∑ α ∈ (Q k).support, monomial α (e.repr ⟨(Q k).coeff α, w841147 k α⟩ t)
  have w468515 : ∀ k, Q k = ∑ t, C ((e t : Φ)) * map (algebraMap κ Φ) (q k t) := by
    intro k
    conv_lhs => rw [(Q k).as_sum]
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_sum (monomial α)]
    congr 1
    have h1 := congrArg (fun y : algebraicClosure κ Φ => (y : Φ)) (e.sum_repr ⟨(Q k).coeff α, w841147 k α⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def] at h1
    exact h1.symm.trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)
  have hnot : ¬ LinearIndependent (MvPolynomial σ κ) (fun k => (q k : Fin d → MvPolynomial σ κ)) := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, w450000, w532320⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hgt : ∀ t, ∑ k, g k * q k t = 0 := by
    intro t
    have := congrFun hg t
    simpa [Finset.sum_apply] using this
  have w298011 : ∑ k, map (algebraMap κ Φ) (g k) * Q k = 0 := by
    have h1 : ∑ k, map (algebraMap κ Φ) (g k) * Q k =
        ∑ t, C ((e t : Φ)) * map (algebraMap κ Φ) (∑ k, g k * q k t) := by
      simp only [w468515, Finset.mul_sum, map_sum, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    simp [hgt]
  have w220496 : ∑ i, C (b i) * map (algebraMap κ Φ) (∑ k, g k * p k i) = 0 := by
    have h1 : ∑ i, C (b i) * map (algebraMap κ Φ) (∑ k, g k * p k i) =
        ∑ k, map (algebraMap κ Φ) (g k) * P k := by
      simp only [P, Finset.mul_sum, map_sum, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have h2 : ∀ k, map (algebraMap κ Φ) (g k) * P k = ℓ * (map (algebraMap κ Φ) (g k) * Q k) := by
      intro k; rw [hQ k]; ring
    simp only [h2, ← Finset.mul_sum, w298011, mul_zero]
  exact w532320 (hc g (fun i => w515947 b hb _ w220496 i) w450000)

theorem w927012 [Unique ι] (h : w897359 j.toRingHom π x lam) (hi : AlgebraicIndependent κ lam)
    (hx : ∃ s, x s ≠ 0) [FiniteDimensional κ (algebraicClosure κ Φ)] {n : ℕ} (b : Fin n → Φ)
    (hb : LinearIndependent κ b) (hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x)) {m : ℕ}
    (c : Fin m → Fin n → adjoin κ (Set.range lam)) (hc : LinearIndependent (adjoin κ (Set.range lam)) c)
    (hf : ∀ k, ∑ i, (c k i : L) * j (b i) = 0) : m ≤ Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  have hden := fun k => w393576 lam (c k)
  choose β hβ p hp using hden
  let w163516 : σ → adjoin κ (Set.range lam) := fun t => ⟨lam t, subset_adjoin κ _ ⟨t, rfl⟩⟩
  have e1 : ∀ r, ((aeval w163516 r : adjoin κ (Set.range lam)) : L) = aeval lam r :=
    w907289 lam w163516 (fun _ => rfl)
  have hc' : LinearIndependent (adjoin κ (Set.range lam)) (fun k i => β k * c k i) := by
    have := hc.units_smul (fun k => Units.mk0 (β k) (hβ k))
    convert this using 1
    funext k i
    simp [Units.smul_def]
  refine w362455 h hx b hb hbx p ?_ ?_
  · intro g hg k
    have hsum : ∑ k, aeval w163516 (g k) • (fun i => β k * c k i) = 0 := by
      funext i
      apply Subtype.val_injective
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero]
      have h3 : ∀ k, ((aeval w163516 (g k) : adjoin κ (Set.range lam)) : L) * (β k * c k i : adjoin κ (Set.range lam)) =
          aeval lam (g k * p k i) := by
        intro k; rw [e1, map_mul, ← hp k i]
      simp only [IntermediateField.coe_mul] at h3
      simp only [h3, ← map_sum, hg i, map_zero]
    have h4 := Fintype.linearIndependent_iff.mp hc' _ hsum k
    have h5 : (aeval lam : MvPolynomial σ κ →ₐ[κ] L) (g k) = aeval lam (0 : MvPolynomial σ κ) := by rw [map_zero, ← e1, h4]; rfl
    exact hi h5
  · intro k
    have hk : ∑ i, ((β k * c k i : adjoin κ (Set.range lam)) : L) * j (b i) = 0 := by
      simp only [IntermediateField.coe_mul, mul_assoc, ← Finset.mul_sum, hf k, mul_zero]
    simpa [hp] using hk

theorem w897359.v259755 [Unique ι] [FiniteDimensional κ (algebraicClosure κ Φ)] (h : w897359 j.toRingHom π x lam)
    (hi : AlgebraicIndependent κ lam) (hx : ∃ s, x s ≠ 0) : Module.finrank κ (Submodule.span κ (Set.range x)) ≤
      Module.finrank (adjoin κ (Set.range lam)) (Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x))) +
        Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  haveI : FiniteDimensional κ (Submodule.span κ (Set.range x)) :=
    FiniteDimensional.span_of_finite κ (Set.finite_range x)
  set n := Module.finrank κ (Submodule.span κ (Set.range x)) with hn
  let bV := Module.finBasis κ (Submodule.span κ (Set.range x))
  let b : Fin n → Φ := fun i => (bV i : Φ)
  have hb : LinearIndependent κ b :=
    bV.linearIndependent.map' (Submodule.span κ (Set.range x)).subtype (Submodule.ker_subtype _)
  let f : (Fin n → adjoin κ (Set.range lam)) →ₗ[adjoin κ (Set.range lam)] L :=
    Fintype.linearCombination (adjoin κ (Set.range lam)) (fun i => j (b i))
  have hrange : LinearMap.range f ≤ Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x)) := by
    rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact w289748 j x lam _ (bV i).2
  have w441061 : Module.finrank (adjoin κ (Set.range lam)) (LinearMap.ker f) ≤
      Module.finrank κ (algebraicClosure κ Φ) := by
    let B := Module.finBasis (adjoin κ (Set.range lam)) (LinearMap.ker f)
    have hB : LinearIndependent (adjoin κ (Set.range lam)) (fun k => (B k : Fin n → adjoin κ (Set.range lam))) :=
      B.linearIndependent.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _)
    have hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x) := fun i => (bV i).2
    have hf : ∀ k, ∑ i, ((B k : Fin n → adjoin κ (Set.range lam)) i : L) * j (b i) = 0 := by
      intro k
      have h1 := (B k).2
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
    exact w927012 h hi hx b hb hbx (fun k => (B k : Fin n → adjoin κ (Set.range lam))) hB hf
  haveI : FiniteDimensional (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_mono hrange
  rw [Module.finrank_fin_fun] at h1
  omega

open IntermediateField.algebraAdjoinAdjoin in
theorem w210486 {ι' : Type} [Fintype ι'] (U : Submodule (adjoin κ (Set.range lam)) L)
    [FiniteDimensional (adjoin κ (Set.range lam)) U] (v : ι' → L)
    (w573381 : LinearIndependent (Algebra.adjoin κ (Set.range lam)) v) (hU : ∀ i, v i ∈ U) :
    Fintype.card ι' ≤ Module.finrank (adjoin κ (Set.range lam)) U := by
  have hK : LinearIndependent (adjoin κ (Set.range lam)) v :=
    (LinearIndependent.iff_fractionRing (Algebra.adjoin κ (Set.range lam)) (adjoin κ (Set.range lam))).mp w573381
  rw [← finrank_span_eq_card hK]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hU i))

theorem w043468 (hrel : ∑ s, lam s * j (x s) = 0) (V : Finset Φ) (b : σ) (o : ℕ)
    (R : MvPolynomial σ Φ) (hR : ∀ α, ((∑ s, X s * C (x s)) ^ o * R).coeff α ∈ Submodule.span κ (V : Set Φ)) :
    j (x b) ^ o * eval₂ j.toRingHom lam R ∈ Submodule.span (adjoin κ (Set.range lam)) (V.image j : Set L) := by
  set K := adjoin κ (Set.range lam)
  set U := Submodule.span K (V.image j : Set L)
  let θ : MvPolynomial σ Φ →+* Polynomial L :=
    eval₂Hom (Polynomial.C.comp j.toRingHom) (fun s => Polynomial.C (lam s) + if s = b then Polynomial.X else 0)
  have e1 : ∀ s, (Polynomial.C (lam s) + (if s = b then Polynomial.X else 0)) * Polynomial.C (j (x s)) =
      Polynomial.C (lam s * j (x s)) + if s = b then Polynomial.C (j (x b)) * Polynomial.X else 0 := by
    intro s
    split_ifs with hs
    · subst hs; rw [Polynomial.C_mul]; ring
    · simp [Polynomial.C_mul]
  have w567970 : θ (∑ s, X s * C (x s)) = Polynomial.C (j (x b)) * Polynomial.X := by
    simp only [θ, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Finset.sum_congr rfl (fun s _ => e1 s), Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← map_sum, hrel, map_zero, zero_add]
    simp only [Finset.mem_univ, ↓reduceIte]
  have w965683 : ∀ R, (θ R).coeff 0 = eval₂ j.toRingHom lam R := by
    intro R
    rw [Polynomial.coeff_zero_eq_eval_zero]
    show (Polynomial.evalRingHom 0).comp θ R = eval₂Hom j.toRingHom lam R
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a; simp [θ]
    · intro s; simp [θ]; split_ifs <;> simp
  have w639332 : ∀ P : MvPolynomial σ Φ, (∀ α, P.coeff α ∈ Submodule.span κ (V : Set Φ)) → ∀ n, (θ P).coeff n ∈ U := by
    intro P hP n
    rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Submodule.sum_mem _ fun α _ => ?_
    have hm : θ (monomial α (P.coeff α)) = Polynomial.C (j (P.coeff α)) * θ (monomial α 1) := by
      simp only [θ, coe_eval₂Hom, eval₂_monomial, RingHom.coe_comp, Function.comp_apply, map_one, one_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hm, Polynomial.coeff_C_mul]
    have hl : θ (monomial α 1) ∈ Polynomial.lifts (algebraMap K L) := by
      simp only [θ, coe_eval₂Hom, eval₂_monomial, map_one, one_mul, RingHom.coe_comp, Function.comp_apply]
      refine Subsemiring.prod_mem _ fun s _ => pow_mem (add_mem ?_ ?_) _
      · exact Polynomial.C_mem_lifts (algebraMap K L) ⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩
      · split_ifs
        · exact Polynomial.X_mem_lifts _
        · exact zero_mem _
    obtain ⟨k, hk⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hl n
    rw [← hk, mul_comm, ← Algebra.smul_def]
    have h1 : j (P.coeff α) ∈ Submodule.span κ (V.image j : Set L) := by
      rw [Finset.coe_image]
      exact Submodule.apply_mem_span_image_of_mem_span j.toLinearMap (hP α)
    exact U.smul_mem k (Submodule.span_le_restrictScalars κ K _ h1)
  have hP := w639332 _ hR o
  rw [map_mul, map_pow, w567970, mul_pow, ← Polynomial.C_pow, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul'] at hP
  simpa only [le_refl, ↓reduceIte, Nat.sub_self, w965683] using hP

theorem w897359.w439489 [Unique ι] (h : w897359 j.toRingHom π x lam) (hi : AlgebraicIndependent κ lam) (hx : ∃ s, x s ≠ 0)
    (V : Finset Φ) (m : ℕ) (hm : m * Module.finrank (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (V.image j : Set L)) < Module.finrank κ (Submodule.span κ (V : Set Φ))) :
    ∃ P : MvPolynomial σ Φ, P ≠ 0 ∧ ∀ α, ((∑ s, X s * C (x s)) ^ m * P).coeff α ∈ Submodule.span κ (V : Set Φ) := by
  obtain ⟨b, hb⟩ := hx
  have hx' : ∃ s, x s ≠ 0 := ⟨b, hb⟩
  have hrel : ∑ s, lam s * j (x s) = 0 := by
    have := h.rel default
    rw [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim (π s) default)] at this
    simpa using this
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  set W := Submodule.span κ (V : Set Φ) with hW
  set K := adjoin κ (Set.range lam) with hK
  set U := Submodule.span K (V.image j : Set L) with hU
  set r := Module.finrank K U with hr
  set A' := Algebra.adjoin κ (Set.range lam) with hA'
  set e := hi.aevalEquiv with he
  let φ : A' →+* MvPolynomial σ Φ := (MvPolynomial.map (algebraMap κ Φ)).comp (e.symm : A' →+* MvPolynomial σ κ)
  let _ : Module A' (MvPolynomial σ Φ) := Module.compHom _ φ
  have w239453 : ∀ (a : A') (R : MvPolynomial σ Φ), a • R = φ a * R := fun _ _ => rfl
  have heval : ∀ a : A', eval₂ j.toRingHom lam (φ a) = (a : L) := by
    intro a
    simp only [φ, RingHom.coe_comp, Function.comp_apply, eval₂_map]
    have : j.toRingHom.comp (algebraMap κ Φ) = algebraMap κ L := by
      ext c; simp
    rw [this, ← aeval_def, ← AlgebraicIndependent.algebraMap_aevalEquiv hi]
    simp [e]
  let w463224 : ℕ → Submodule A' (MvPolynomial σ Φ) := fun o =>
    { carrier := {R | ∀ α, (ℓ ^ o * R).coeff α ∈ W}
      add_mem' := by
        intro a c ha hc α
        simpa [mul_add] using add_mem (ha α) (hc α)
      zero_mem' := by intro α; simp
      smul_mem' := by
        intro a R hR α
        rw [w239453, mul_left_comm, coeff_mul]
        refine Submodule.sum_mem _ fun p _ => ?_
        simp only [φ, RingHom.coe_comp, Function.comp_apply, coeff_map]
        rw [← Algebra.smul_def]
        exact W.smul_mem _ (hR p.2) }
  have w008207 : ∀ o R, R ∈ w463224 o ↔ ∀ α, (ℓ ^ o * R).coeff α ∈ W := fun _ _ => Iff.rfl
  let ev : MvPolynomial σ Φ →ₗ[A'] L :=
    { toFun := fun R => eval₂ j.toRingHom lam R
      map_add' := fun _ _ => eval₂_add _ _
      map_smul' := fun a R => by
        simp only [RingHom.id_apply]
        rw [w239453, eval₂_mul, heval]
        rfl }
  have step : ∀ o, Module.rank A' (w463224 o) ≤ Module.rank A' (w463224 (o + 1)) + r := by
    intro o
    let f := ev ∘ₗ (w463224 o).subtype
    let g : w463224 (o + 1) →ₗ[A'] w463224 o :=
      { toFun := fun R => ⟨ℓ * R.1, by
          rw [w008207]; intro α; rw [← mul_assoc, ← pow_succ]; exact (w008207 _ _).mp R.2 α⟩
        map_add' := fun R S => by ext1; simp [mul_add]
        map_smul' := fun a R => by ext1; simp only [SetLike.val_smul, RingHom.id_apply, w239453]; ring }
    have w441061 : LinearMap.ker f ≤ LinearMap.range g := by
      intro R hR
      have h0 : eval₂ j.toRingHom lam R.1 = 0 := hR
      obtain ⟨R', hR'⟩ := (h.v569334 hx' R.1).mp h0
      have hm : R' ∈ w463224 (o + 1) := by
        rw [w008207]; intro α; rw [pow_succ, mul_assoc, ← hR']; exact (w008207 _ _).mp R.2 α
      exact ⟨⟨R', hm⟩, Subtype.ext hR'.symm⟩
    have hrange : Module.rank A' (LinearMap.range f) ≤ r := by
      apply rank_le
      intro s hs
      have hc : j (x b) ^ o ≠ 0 := pow_ne_zero _ ((map_ne_zero j).mpr hb)
      have hinj : LinearMap.ker (LinearMap.mulLeft A' (j (x b) ^ o) ∘ₗ (LinearMap.range f).subtype) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        exact (mul_right_injective₀ hc).comp Subtype.val_injective
      have w573381 := hs.map' _ hinj
      rw [← Fintype.card_coe]
      refine w210486 U _ w573381 ?_
      intro i
      obtain ⟨R, w897961⟩ := (i : LinearMap.range f).2
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply]
      rw [← w897961]
      exact w043468 hrel V b o R.1 ((w008207 _ _).mp R.2)
    rw [← LinearMap.rank_range_add_rank_ker f, add_comm]
    exact add_le_add ((Submodule.rank_mono w441061).trans (rank_range_le g)) hrange
  have chain : ∀ n : ℕ, Module.rank A' (w463224 0) ≤ Module.rank A' (w463224 n) + ((n * r : ℕ) : Cardinal) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ Module.rank A' (w463224 n) + ((n * r : ℕ) : Cardinal) := ih
        _ ≤ (Module.rank A' (w463224 (n + 1)) + r) + ((n * r : ℕ) : Cardinal) := add_le_add (step n) le_rfl
        _ = _ := by push_cast; ring
  have w800715 : ((Module.finrank κ W : ℕ) : Cardinal) ≤ Module.rank A' (w463224 0) := by
    let w188202 := Module.finBasis κ W
    have w148642 : LinearIndependent κ (fun i => (w188202 i : Φ)) :=
      w188202.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    let v : Fin (Module.finrank κ W) → w463224 0 := fun i => ⟨C (w188202 i : Φ), by
      rw [w008207]; intro α; rw [pow_zero, one_mul, coeff_C]; split_ifs
      · exact (w188202 i).2
      · exact zero_mem _⟩
    have w573381 : LinearIndependent A' v := by
      rw [linearIndependent_iff']
      intro s g hg i hi'
      have hg' : ∑ i ∈ s, φ (g i) * C (w188202 i : Φ) = 0 := by
        have := congrArg Subtype.val hg
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, v, w239453] using this
      have w734129 : ∀ α, ∀ i ∈ s, (e.symm (g i)).coeff α = 0 := by
        intro α
        have h3 : ∑ i ∈ s, (e.symm (g i)).coeff α • (w188202 i : Φ) = 0 := by
          have h2 := congrArg (fun p => p.coeff α) hg'
          simp only [coeff_sum] at h2
          rw [show (0 : MvPolynomial σ Φ).coeff α = 0 from rfl] at h2
          rw [← h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, coeff_C_mul, Algebra.smul_def, mul_comm]
          simp [φ, coeff_map]
        exact linearIndependent_iff'.mp w148642 s (fun i => (e.symm (g i)).coeff α) h3
      have : e.symm (g i) = 0 := by ext α; exact w734129 α i hi'
      simpa using this
    simpa using w573381.cardinal_le_rank
  have hbot : w463224 m ≠ ⊥ := by
    intro w055743
    have h1 := w800715.trans (chain m)
    rw [w055743, rank_bot, zero_add, Nat.cast_le] at h1
    omega
  obtain ⟨R, hR, w221876⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨R, w221876, hR⟩
end

end
end w955610
