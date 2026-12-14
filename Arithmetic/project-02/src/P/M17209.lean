module

public import P.M32653

@[expose] public section

noncomputable section

namespace w439130.V.w052580.w552718

open w439130.V.w052580 MvPolynomial NumberField Module w439130.V.w618655 w351061

theorem w592472 {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {t : Fin n → K} {x : K} (ht : AlgebraicIndependent ℚ t) (hx : w854558 g t x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) x := by
  by_contra hnot
  obtain ⟨H, hH, -, w107972⟩ := hx
  have hind : AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x t :=
    AlgebraicIndependent.option_iff.2 ⟨ht, hnot⟩
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  apply algebraicIndependent_iff_injective_aeval.1 hind
  rw [MvPolynomial.aeval_map_algebraMap, map_zero, map_zero, w107972]

theorem w926249 {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {n g : ℕ} {ι : Type} (t : Fin n → K) (w : ι → K)
    (ht : AlgebraicIndependent ℚ t) (hw : ∀ o, w854558 g t (w o)) (hgen : gen w = ⊤) :
    w502629 k K n := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have w188908 : ∀ o, IsIntegral L (w o) := fun o =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (w592472 ht (hw o))).isIntegral
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
      (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  have halg : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨o, ho⟩ => ho ▸ w188908 o
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin L (Set.range w) := by
      have : z ∈ gen w := hgen ▸ IntermediateField.mem_top
      exact hle this
    exact (IntermediateField.isAlgebraic_iff
      (x := (⟨z, hz⟩ : IntermediateField.adjoin L (Set.range w)))).1 (halg.isAlgebraic _)
  have w775088 : IsTranscendenceBasis ℚ t :=
    ht.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 hL)
  exact ⟨t, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).1 w775088⟩

theorem w935386 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (a : k) :
    algebraMap k K a ∈ O := by
  set x := algebraMap k K a
  have hx : IsIntegral ℚ x := (Algebra.IsIntegral.isIntegral a).map (algebraMap k K).toRatAlgHom
  let φ : ℚ →+* O := (algebraMap ℚ K).codRestrict O fun q => by
    rw [eq_ratCast]
    exact hO q
  have hφ : (algebraMap O K).comp φ = algebraMap ℚ K := by
    ext q
    rfl
  have w538510 : IsIntegral O x := by
    refine ⟨(minpoly ℚ x).map φ, (minpoly.monic hx).map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp w538510
  rw [← hy]
  exact y.2

theorem w319041 {K : Type} [Field K] (O : ValuationSubring K) {u : K}
    (hu : u ∈ O) : O.valuation u = 1 ∨ O.valuation (1 + u) = 1 := by
  rcases (O.valuation_le_one_iff u).mpr hu |>.lt_or_eq with h | h
  · right
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  · exact Or.inl h

theorem w154138 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hS : w924231) (hR : w613402) (hF : w330179)
    {n m : ℕ} (hn : w502629 k K n) (y : Fin 0 → K) (A : w624375 y n) (t : Fin n → K)
    (f : Fin (n + 1) → K) (hf : w736076 k m t f) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hA : ∀ i, A.x i ∈ O) (i : Fin (n + 1)) :
    ∃ h ∈ O, (f i • (PiTensorProduct.tprod K fun _ : Fin m => w172914 k n t : w187923 k K n m)) =
      h • (PiTensorProduct.tprod K fun _ : Fin m => w172914 k n fun l => A.x (.inl l)) := by
  set B : Subalgebra k K := Algebra.adjoin k (Set.range A.x) with hB
  obtain ⟨w387345, hdiff⟩ := hS k K n y A hn
  have w868228 : ∀ z ∈ B, z ∈ O := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hA j
    | algebraMap a => exact hk a
    | add a b _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul a b _ _ ha hb => exact O.mul_mem _ _ ha hb
  let ι : B →+* O :=
    { toFun := fun z => ⟨z, w868228 z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let q : PrimeSpectrum B := ⟨(IsLocalRing.maximalIdeal O).comap ι, inferInstance⟩
  have hloc : ∀ z ∈ w730142 B q, z ∈ O := by
    rintro z ⟨s, hs, w240261⟩
    have hunit : IsUnit (ι s) := by
      by_contra w247376
      exact hs ((IsLocalRing.mem_maximalIdeal _).2 w247376)
    obtain ⟨v, w573381⟩ := hunit.exists_left_inv
    have hv' : (v : K) * (s : K) = 1 := by
      have := congrArg (fun r : O => (r : K)) w573381
      simpa [ι] using this
    have hz : z = (v : K) * ((s : K) * z) := by
      rw [← mul_assoc, hv', one_mul]
    rw [hz]
    exact O.mul_mem _ _ v.2 (w868228 _ w240261)
  have w456579 : ∀ l, A.x (.inl l) ∈ w730142 B q := by
    intro l
    refine ⟨1, ?_, ?_⟩
    · exact q.2.ne_top' ∘ fun h => (Ideal.eq_top_iff_one _).2 h
    · rw [OneMemClass.coe_one, one_mul]
      exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hreg := hR k K n m B w387345 hn _ (hf.2 i) q
  obtain ⟨h, hh, he⟩ := hF k K n m B q (fun l => A.x (.inl l)) w456579 (hdiff q) q le_rfl _ hreg
  exact ⟨h, hloc h hh, he⟩

def w294856 {K : Type} [Field K] [CharZero K] {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K))
    (z : Fin n → K) : K :=
  (Matrix.of fun i j => w107538 j (z i)).det

theorem w940237 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : w892421) {n m : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K))
    {t u : Fin n → K} {a h : K}
    (he : (a • (PiTensorProduct.tprod K fun _ : Fin m => w172914 k n t : w187923 k K n m)) =
      h • (PiTensorProduct.tprod K fun _ : Fin m => w172914 k n u)) :
    a * w294856 w107538 t ^ m = h * w294856 w107538 u ^ m := by
  obtain ⟨ev, -, w000881⟩ := hE k K n m w107538
  have ht := w000881 fun _ => t
  have hu := w000881 fun _ => u
  have h1 := congrArg ev he
  rw [map_smul, map_smul, ht, hu] at h1
  simpa [w294856, smul_eq_mul, Finset.prod_const] using h1

theorem w790931 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : w892421) {n m : ℕ} (hm : 0 < m)
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) {u : Fin n → K} {h : K}
    (he : (h • (PiTensorProduct.tprod K fun _ : Fin m => w172914 k n u : w187923 k K n m)) ≠ 0) :
    w294856 w107538 u ≠ 0 := by
  intro h0
  obtain ⟨ev, hinj, w000881⟩ := hE k K n m w107538
  have hu := w000881 fun _ => u
  apply he
  apply hinj
  rw [map_zero, map_smul, hu]
  simp only [w294856] at h0
  simp [Finset.prod_const, h0, hm.ne']

theorem w561755 (P : Pair) (z : Fin P.n → P.K) :
    P.w965591 z = w294856 P.w107538 z / ∏ i, z i := by
  have h := Matrix.det_mul_column (fun i => (z i)⁻¹) (Matrix.of fun i j => P.w107538 j (z i))
  simp only [Matrix.of_apply] at h
  rw [Pair.w965591, w294856, div_eq_inv_mul, ← Finset.prod_inv_distrib, ← h]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem w448878 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (u : Fin n → K) (c : Fin n → Bool) :
    w294856 w107538 (fun i => if c i then 1 + u i else u i) = w294856 w107538 u := by
  unfold w294856
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs <;> simp

def w116844 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) :
    IntermediateField ℚ K where
  carrier := {z | D z = 0}
  mul_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a * b) = 0 by
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a + b) = 0 by
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a (ha : D a = 0) := show D a⁻¹ = 0 by rw [Derivation.leibniz_inv, ha, smul_zero]

def w890036 {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (D : Derivation ℚ K K) (hD : ∀ a ∈ L, D a = 0) : Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' a z := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [Derivation.leibniz, show D (algebraMap L K a) = 0 from hD _ a.2, smul_zero, add_zero,
      smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem w656541 {K : Type} [Field K] [CharZero K]
    {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (D : Derivation ℚ K K)
    (hD : ∀ i, D (t i) = 0) : D = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have hL : ∀ a ∈ L, D a = 0 := fun a ha =>
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hD i) : L ≤ w116844 D) ha
  have : Algebra.IsAlgebraic L K := ht.isAlgebraic_field
  ext z
  have hsep : (minpoly L z).Separable := Algebra.IsSeparable.isSeparable L z
  have hz := (w890036 L D hL).map_aeval (minpoly L z) z
  rw [minpoly.aeval, map_zero] at hz
  have w713276 := hsep.aeval_derivative_ne_zero (minpoly.aeval L z)
  have w728137 : Polynomial.aeval z (Polynomial.derivative (minpoly L z)) * D z = 0 := by
    rw [hz]; rfl
  simpa [w713276] using w728137

theorem w950963 {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {ι : Type} (t : Fin n → K) (w : ι → K) (ht : AlgebraicIndependent ℚ t)
    (hw : ∀ o, w854558 g t (w o)) (hgen : gen w = ⊤) : IsTranscendenceBasis ℚ t := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have w188908 : ∀ o, IsIntegral L (w o) := fun o =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (w592472 ht (hw o))).isIntegral
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
      (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  have halg : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨o, ho⟩ => ho ▸ w188908 o
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin L (Set.range w) := by
      have : z ∈ gen w := hgen ▸ IntermediateField.mem_top
      exact hle this
    exact (IntermediateField.isAlgebraic_iff
      (x := (⟨z, hz⟩ : IntermediateField.adjoin L (Set.range w)))).1 (halg.isAlgebraic _)
  exact ht.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 hL)

theorem w859700 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t) :
    w294856 w107538 t ≠ 0 := by
  intro h
  obtain ⟨v, w573381, w975856⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply w573381
  have hD : ∑ j, v j • w107538 j = 0 := by
    apply w656541 ht
    intro i
    have := congrFun w975856 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    have hsum : (∑ j, v j • w107538 j : Derivation ℚ K K) (t i) = ∑ j, v j • w107538 j (t i) := by
      rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
      simp
    rw [hsum, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact funext fun j => Fintype.linearIndependent_iff.1 w107538.linearIndependent v hD j

def w869073 {K : Type} [Field K] (z : K) : Fin 3 → K := ![z, 1 + z, 1 + z⁻¹]

theorem w871413 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : K)
    (c : Fin 3) : D (w869073 z c) = ![1, 1, -(z⁻¹ ^ 2)] c * D z := by
  fin_cases c
  · simp [w869073]
  · simp [w869073]
  · simp [w869073, Derivation.leibniz_inv, smul_eq_mul]

theorem w677129 {K : Type} [Field K] (O : ValuationSubring K) (z : K) :
    ∃ c, O.valuation (w869073 z c) = 1 := by
  rcases lt_trichotomy (O.valuation z) 1 with h | h | h
  · refine ⟨1, ?_⟩
    change O.valuation (1 + z) = 1
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  · exact ⟨0, h⟩
  · refine ⟨2, ?_⟩
    change O.valuation (1 + z⁻¹) = 1
    have w573381 : O.valuation z⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans h)).2 h
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]

theorem w356022 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (ht : ∀ l, t l ≠ 0)
    (c : Fin n → Fin 3) (hj : w294856 w107538 t ≠ 0) :
    w294856 w107538 (fun l => w869073 (t l) (c l)) ≠ 0 := by
  have h : w294856 w107538 (fun l => w869073 (t l) (c l)) =
      (∏ l, (![1, 1, -((t l)⁻¹ ^ 2)] : Fin 3 → K) (c l)) * w294856 w107538 t := by
    unfold w294856
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact w871413 (w107538 j) (t i) (c i)
  rw [h]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => ?_) hj
  have hl := ht l
  generalize c l = d
  fin_cases d <;> simp [hl]

def v761929 {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K}
    (A : Fin J → w624375 y n) (t : Fin n → K) : (Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3) → K
  | .inl p => if p.2.2 then 1 + (A p.1).x (.inl p.2.1) else (A p.1).x (.inl p.2.1)
  | .inr p => w869073 (t p.1) p.2

theorem w911203 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : w892421) (hS : w924231) (hR : w613402)
    (hF : w330179) {n m J : ℕ} (hn : w502629 k K n)
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (w802162 : IsTranscendenceBasis ℚ t)
    (f : Fin (n + 1) → K) (hf : w736076 k m t f) (y : Fin 0 → K)
    (A : Fin J → w624375 y n) (hA : v028727 A) (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) :
    ∃ I : Fin n → (Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3), w294856 w107538 (v761929 A t ∘ I) ≠ 0 ∧
      (∀ l, O.valuation (v761929 A t (I l)) = 1) ∧
      ∀ i, f i * w294856 w107538 t ^ m / (w294856 w107538 (v761929 A t ∘ I) / ∏ l, v761929 A t (I l)) ^ m ∈ O := by
  classical
  have hk := w935386 (k := k) O hO
  have hgy : ∀ c ∈ gen y, c ∈ O := by
    intro c hc
    have hy : gen y = ⊥ := by
      rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
    rw [hy, IntermediateField.mem_bot] at hc
    obtain ⟨q, rfl⟩ := hc
    simpa [eq_ratCast] using hO q
  obtain ⟨j, hj⟩ := hA O hgy
  have w038838 := hf.1.1
  have w268762 : w294856 w107538 t ≠ 0 := w859700 w107538 t w802162
  have w713276 : ∀ z : K, O.valuation z = 1 → z ≠ 0 := fun z hz h => by
    rw [h, map_zero] at hz; exact zero_ne_one hz
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hc : ∀ l, ∃ c, O.valuation (w869073 (t l) c) = 1 := fun l =>
      w677129 O (t l)
    choose c hc using hc
    refine ⟨fun l => .inr (l, c l), ?_, fun l => hc l, fun i => ?_⟩
    · exact w356022 w107538 t (fun l => w802162.1.ne_zero l) c w268762
    · simp only [pow_zero, div_one, mul_one]
      obtain ⟨h, w025590, he⟩ := w154138 hS hR hF hn y (A j) t f hf O hk hj i
      have hW : (PiTensorProduct.tprod K fun _ : Fin 0 => w172914 k n t : w187923 k K n 0) =
          PiTensorProduct.tprod K fun _ : Fin 0 => w172914 k n fun l => (A j).x (.inl l) :=
        congrArg _ (Subsingleton.elim _ _)
      rw [← hW] at he
      have w547309 : (PiTensorProduct.tprod K fun _ : Fin 0 => w172914 k n t : w187923 k K n 0) ≠ 0 :=
        fun h0 => w038838 (by simp only [h0, smul_zero])
      have hfi : f i = h := by
        rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at he
        exact sub_eq_zero.1 (he.resolve_right w547309)
      rw [hfi]; exact w025590
  · set u : Fin n → K := fun l => (A j).x (.inl l) with hu
    set c : Fin n → Bool := fun l => decide (O.valuation (u l) ≠ 1) with hc
    have hcu : ∀ l, O.valuation (if c l then 1 + u l else u l) = 1 := by
      intro l
      by_cases h1 : O.valuation (u l) = 1
      · simp [hc, h1]
      · simpa [hc, h1] using (w319041 O (hj (.inl l))).resolve_left h1
    have hframe : v761929 A t ∘ (fun l => .inl (j, l, c l)) = fun l => if c l then 1 + u l else u l := by
      funext l; simp [v761929, hu]
    obtain ⟨h0, -, he0⟩ := w154138 hS hR hF hn y (A j) t f hf O hk hj 0
    have w844594 : w294856 w107538 u ≠ 0 := w790931 hE hm w107538 (by rw [← he0]; exact w038838)
    refine ⟨fun l => .inl (j, l, c l), ?_, fun l => ?_, fun i => ?_⟩
    · rw [hframe, w448878]; exact w844594
    · have := congrFun hframe l
      simp only [Function.comp_apply] at this
      rw [this]; exact hcu l
    · obtain ⟨h, w025590, he⟩ := w154138 hS hR hF hn y (A j) t f hf O hk hj i
      have key : f i * w294856 w107538 t ^ m = h * w294856 w107538 u ^ m := w940237 hE w107538 he
      have hz : ∀ l, v761929 A t (.inl (j, l, c l)) = if c l then 1 + u l else u l := fun l =>
        congrFun hframe l
      have w728137 : ∏ l, v761929 A t (.inl (j, l, c l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun l _ => by rw [hz]; exact w713276 _ (hcu l)
      have heq : f i * w294856 w107538 t ^ m / (w294856 w107538 (v761929 A t ∘ fun l => .inl (j, l, c l)) /
          ∏ l, v761929 A t (.inl (j, l, c l))) ^ m = h * (∏ l, v761929 A t (.inl (j, l, c l))) ^ m := by
        rw [hframe, w448878, key, div_pow, div_div_eq_mul_div, mul_right_comm,
          mul_div_cancel_right₀ _ (pow_ne_zero _ w844594)]
      rw [heq]
      refine mul_mem w025590 (pow_mem (prod_mem fun l _ => ?_) _)
      rw [hz]
      split_ifs
      · exact add_mem (one_mem _) (hj (.inl l))
      · exact hj (.inl l)

theorem w161690 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} {t : Fin n → K} {f : Fin (n + 1) → K} (hf : w736076 k m t f)
    {c : K} (hc : c ≠ 0) : AlgebraicIndependent ℚ fun i : Fin n => f i.succ * c / (f 0 * c) := by
  obtain ⟨⟨w038838, gg, hgi, hgr⟩, -⟩ := hf
  have w547309 : (PiTensorProduct.tprod K fun _ : Fin m => w172914 k n t : w187923 k K n m) ≠ 0 :=
    fun h0 => w038838 (by simp only [h0, smul_zero])
  have w029106 : f 0 ≠ 0 := fun h0 => w038838 (by simp only [h0, zero_smul])
  have w596599 : ∀ i, f i.succ = gg i * f 0 := by
    intro i
    have h := hgr i
    simp only [smul_smul] at h
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_right w547309)
  have w990265 : (fun i : Fin n => f i.succ * c / (f 0 * c)) = gg := by
    funext i; rw [w596599]; field_simp
  rw [w990265]
  exact hgi.restrictScalars (algebraMap ℚ k).injective

theorem w267444 {e : ℕ} {σ F : Type} [CommRing F] {t t' : σ → F}
    (h : ∀ l, t l = t' l) (hE : w536890 e t) : w536890 e t' := by
  obtain ⟨H, h0, hb, w573381⟩ := hE
  exact ⟨H, h0, hb, funext h ▸ w573381⟩

theorem w328571 {K : Type} [Field K] (O : ValuationSubring K) {z : K}
    (h : O.valuation z = 1) : z ≠ 0 := fun h0 => by
  rw [h0, map_zero] at h; exact zero_ne_one h

def w277304 {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K}
    (A : Fin J → w624375 y n) (t : Fin n → K) :
    Fin (Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3))) → K :=
  fun j => v761929 A t ((Fintype.equivFin _).symm j)

theorem w674335 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : w892421) (hS : w924231) (hR : w613402)
    (hF : w330179) {n m J : ℕ} (hn : w502629 k K n)
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (w802162 : IsTranscendenceBasis ℚ t)
    (f : Fin (n + 1) → K) (hf : w736076 k m t f) (y : Fin 0 → K)
    (A : Fin J → w624375 y n) (hA : v028727 A) (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) :
    ∃ I : Fin n → Fin (Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3))),
      w294856 w107538 (fun l => w277304 A t (I l)) / ∏ l, w277304 A t (I l) ≠ 0 ∧
      (∀ l, O.valuation (w277304 A t (I l)) = 1) ∧
      ∀ i, f i * w294856 w107538 t ^ m /
        (w294856 w107538 (fun l => w277304 A t (I l)) / ∏ l, w277304 A t (I l)) ^ m ∈ O := by
  obtain ⟨I, w260200, w704681, hIm⟩ := w911203 hE hS hR hF hn w107538 t w802162 f hf y A hA O hO
  have hc : (fun l => w277304 A t (Fintype.equivFin _ (I l))) = fun l => v761929 A t (I l) := by
    funext l; simp [w277304]
  have w713276 : ∀ l, v761929 A t (I l) ≠ 0 := fun l => w328571 O (w704681 l)
  refine ⟨fun l => Fintype.equivFin _ (I l), ?_, fun l => ?_, fun i => ?_⟩
  · rw [hc]
    exact div_ne_zero w260200 (Finset.prod_ne_zero_iff.2 fun l _ => w713276 l)
  · have := congrFun hc l
    rw [this]; exact w704681 l
  · rw [hc]; exact hIm i

theorem w003435 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : w892421) (hS : w924231) (hR : w613402)
    (hF : w330179) {ι : Type} [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m J : ℕ}
    (hn : w502629 k K n) (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K)
    (w802162 : IsTranscendenceBasis ℚ t) (f : Fin (n + 1) → K) (hf : w736076 k m t f)
    (y : Fin 0 → K) (A : Fin J → w624375 y n) (hA : v028727 A) :
    w056610.w369756 (w258928 w hw w107538) m 0 (w277304 A t : _ → K)
      (fun i => f i * w294856 w107538 t ^ m) := by
  intro O b' hO _
  obtain ⟨I, h1, h2, h3⟩ := w674335 hE hS hR hF hn w107538 t w802162 f hf y A hA O hO
  refine ⟨I, ?_, fun i => ?_, fun _ l => h2 l⟩
  · rw [w561755]; exact h1
  · rw [w561755, pow_zero, one_mul]; exact h3 i

theorem w395922 {K : Type} [Field K] {m : ℕ} {a J p : K} (w513829 : J ≠ 0) : a * J ^ m / (J / p) ^ m = a * p ^ m := by
  rw [div_pow, div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ w513829)]

theorem w002892 {G : ℕ → ℕ} (hG : w767388 G) {J n c : ℕ} (w513829 : J ≤ c)
    (hn : 2 * n + 3 ≤ c) :
    Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ G (G c) := by
  have h1 := w063314 hG (a := J) (b := n * 2) (c := c) w513829 (by omega)
  have h3 := w063314 hG (a := n) (b := 3) (c := c) (by omega) (by omega)
  have h4 := w205599 hG (a := J * (n * 2)) (b := n * 3) (c := G c) h1 h3
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem w799702 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)


end w439130.V.w052580.w552718
