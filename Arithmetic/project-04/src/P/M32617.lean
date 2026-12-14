import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w217887
open IntermediateField Set Polynomial
variable {k F K L B P ι : Type} [Field k] [Field F] [Field K] [Field L] [Field B]

theorem den [Algebra F L] [Fintype ι] (ρ : P → L) (h1 : (1 : L) ∈ range ρ) (w : ι → L) (hw : ∀ i, w i ∈ adjoin F (range ρ)) :
    ∃ (C : ℕ) (f : L), f ≠ 0 ∧ f ∈ Submodule.span F (range ρ) ^ C ∧ ∀ i, f * w i ∈ Submodule.span F (range ρ) ^ C := by
  classical
  have o : 1 ≤ Submodule.span F (range ρ) := Submodule.one_le.2 (Submodule.subset_span h1)
  have mono : ∀ {a : L} {C C' : ℕ}, C ≤ C' → a ∈ Submodule.span F (range ρ) ^ C → a ∈ Submodule.span F (range ρ) ^ C' :=
    fun l h => pow_le_pow_right' o l h
  have ev : ∀ a ∈ Algebra.adjoin F (range ρ), ∃ C, a ∈ Submodule.span F (range ρ) ^ C := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, (pow_one (Submodule.span F (range ρ))).symm ▸ Submodule.subset_span hx⟩
    | algebraMap c => exact ⟨0, (pow_zero (Submodule.span F (range ρ))).symm ▸ Submodule.algebraMap_mem c⟩
    | add x y _ _ a b =>
      obtain ⟨C, a⟩ := a
      obtain ⟨C', b⟩ := b
      exact ⟨max C C', add_mem (mono (le_max_left _ _) a) (mono (le_max_right _ _) b)⟩
    | mul x y _ _ a b =>
      obtain ⟨C, a⟩ := a
      obtain ⟨C', b⟩ := b
      exact ⟨C + C', (pow_add (Submodule.span F (range ρ)) C C').symm ▸ Submodule.mul_mem_mul a b⟩
  have w807418 : ∀ i, ∃ s ∈ Algebra.adjoin F (range ρ), s ≠ 0 ∧ s * w i ∈ Algebra.adjoin F (range ρ) := fun i => by
    obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 (hw i)
    by_cases z : s = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [e, z, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨s, hs, z, by rw [e, mul_div_cancel₀ _ z]; exact hr⟩
  choose s hs s0 w169351 using w807418
  obtain ⟨C₀, h₀⟩ := ev _ (prod_mem fun i (_ : i ∈ Finset.univ) => hs i)
  have e2 : ∀ i, ∃ C, (∏ j, s j) * w i ∈ Submodule.span F (range ρ) ^ C := fun i => ev _ (by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact mul_mem (prod_mem fun j _ => hs j) (w169351 i))
  choose C hC using e2
  exact ⟨max C₀ (Finset.univ.sup C), _, Finset.prod_ne_zero_iff.2 fun i _ => s0 i, mono (le_max_left _ _) h₀,
    fun i => mono (le_max_of_le_right (Finset.le_sup (Finset.mem_univ i))) (hC i)⟩

theorem w683382 [Algebra F L] [Algebra F B] [Fintype ι] (α : ι → B →ₐ[F] L) (ρ : P → B) (G : L) (U : Submodule F L)
    (h : ∀ π : ι → P, G * ∏ l, α l (ρ (π l)) ∈ U) (C : ℕ) (f : ι → B) (hf : ∀ l, f l ∈ Submodule.span F (range ρ) ^ C) :
    G ^ C * ∏ l, α l (f l) ∈ U ^ C := by
  have a : Submodule.span F {G} * ∏ l, Submodule.span F (range (α l ∘ ρ)) ≤ U := by
    rw [Submodule.prod_span, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, x, hx, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod _ _).1 hx
    choose π hπ using hg
    have := h π
    simp only [← hπ]
    exact this
  refine pow_le_pow_left' a C ?_
  rw [mul_pow, ← Finset.prod_pow]
  refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self G) C) ?_
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.prod_span_singleton]
  refine Finset.prod_le_prod fun l _ => ?_
  rw [Submodule.span_singleton_le_iff_mem, range_comp]
  have := Submodule.mem_map_of_mem (f := (α l).toLinearMap) (hf l)
  rwa [Submodule.map_pow, Submodule.map_span] at this

theorem v485831 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Algebra K L] (v : Valuation L Γ) {p : K[X]} (m : p.Monic) {x : L} (e : aeval x p = 0)
    {γ : Γ} (h1 : 1 ≤ γ) (h : ∀ n, v (algebraMap K L (p.coeff n)) ≤ γ) : v x ≤ γ := by
  by_contra! lt
  have x1 : 1 < v x := h1.trans_lt lt
  have x0 : 0 < v x := zero_lt_one.trans x1
  rw [aeval_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, one_smul, add_eq_zero_iff_eq_neg] at e
  have : v (∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i) < v x ^ p.natDegree := v.map_sum_lt (pow_pos x0 _).ne' fun i hi => by
    rw [Algebra.smul_def, map_mul, map_pow]
    calc _ ≤ γ * v x ^ i := mul_le_mul' (h i) le_rfl
      _ < v x * v x ^ i := mul_lt_mul_of_pos_right lt (pow_pos x0 _)
      _ = v x ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ x1.le (Finset.mem_range.1 hi)
  rw [e, v.map_neg, map_pow] at this
  exact lt_irrefl _ this

theorem w228561 [CharZero K] [Algebra K B] [FiniteDimensional K B] [Fintype ι] (b : ι → B) :
    ∃ (θ : B) (χ : K[X]) (T : Finset K), ∀ (K' L : Type) [Field K'] [Field L] [Algebra K' L] (β : K →+* K') (α : B →+* L),
      (∀ a, algebraMap K' L (β a) = α (algebraMap K B a)) → (∀ x, α x ∈ adjoin K' {α θ}) ∧ (χ.map β).Monic ∧ aeval (α θ) (χ.map β) = 0 ∧
      ∀ O : ValuationSubring L, (∀ γ, 1 ≤ γ → (∀ a : T, O.valuation (algebraMap K' L (β a)) ≤ γ) → ∀ i, O.valuation (α (b i)) ≤ γ) ∧
        ((∀ a : T, algebraMap K' L (β a) ∈ O) → (∀ n, algebraMap K' L ((χ.map β).coeff n) ∈ O) ∧ O.valuation (aeval (α θ) (χ.map β).derivative) = 1) := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K B
  let u : Option (Option ι) → B := fun j => j.elim θ fun j => j.elim (aeval θ (minpoly K θ).derivative)⁻¹ b
  refine ⟨θ, minpoly K θ, Finset.univ.biUnion fun j => (minpoly K (u j)).coeffs, fun K' L _ _ _ β α h => ?_⟩
  have ev : ∀ (p : K[X]) (x : B), α (aeval x p) = aeval (α x) (p.map β) := fun p x => map_aeval_eq_aeval_map (RingHom.ext h) p x
  have w097175 : ∀ x : B, (minpoly K x).Monic := fun x => minpoly.monic (Algebra.IsIntegral.isIntegral x)
  refine ⟨fun x => ?_, (w097175 θ).map β, by rw [← ev, minpoly.aeval, map_zero], fun O => ?_⟩
  · have hx : x ∈ adjoin K {θ} := hθ ▸ trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hx ▸ mem_adjoin_simple_self _ _
    | algebraMap c => exact h c ▸ IntermediateField.algebraMap_mem _ _
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | inv x _ a => rw [map_inv₀]; exact inv_mem a
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
  have cf : ∀ γ, (∀ a : (Finset.univ.biUnion fun j => (minpoly K (u j)).coeffs : Finset K), O.valuation (algebraMap K' L (β a)) ≤ γ) →
      ∀ j n, O.valuation (algebraMap K' L (((minpoly K (u j)).map β).coeff n)) ≤ γ := fun γ hγ j n => by
    rw [coeff_map]
    by_cases z : (minpoly K (u j)).coeff n = 0
    · simp [z]
    · exact hγ ⟨_, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, coeff_mem_coeffs z⟩⟩
  have w022064 : ∀ γ, 1 ≤ γ → (∀ a : (Finset.univ.biUnion fun j => (minpoly K (u j)).coeffs : Finset K), O.valuation (algebraMap K' L (β a)) ≤ γ) →
      ∀ j, O.valuation (α (u j)) ≤ γ := fun γ h1 hγ j =>
    v485831 O.valuation ((w097175 (u j)).map β) (by rw [← ev, minpoly.aeval, map_zero]) h1 (cf γ hγ j)
  refine ⟨fun γ h1 hγ i => w022064 γ h1 hγ (some (some i)), fun hT => ?_⟩
  have hT' := fun a => (O.valuation_le_one_iff _).2 (hT a)
  have c0 : ∀ n, algebraMap K' L (((minpoly K θ).map β).coeff n) ∈ O := fun n => (O.valuation_le_one_iff _).1 (cf 1 hT' none n)
  have t0 : α θ ∈ O := (O.valuation_le_one_iff _).1 (w022064 1 le_rfl hT' none)
  have d0 : aeval θ (minpoly K θ).derivative ≠ 0 := (Algebra.IsSeparable.isSeparable K θ).aeval_derivative_ne_zero (minpoly.aeval K θ)
  have d1 : O.valuation (α (aeval θ (minpoly K θ).derivative)⁻¹) ≤ 1 := w022064 1 le_rfl hT' (some none)
  refine ⟨c0, le_antisymm ((O.valuation_le_one_iff _).2 ?_) ?_⟩
  · rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, coeff_derivative, map_mul, map_add (algebraMap K' L), map_natCast, map_one]
    exact mul_mem (mul_mem (c0 _) (add_mem (natCast_mem _ _) (one_mem _))) (pow_mem t0 _)
  · rw [derivative_map, ← ev]
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 ((map_ne_zero α).2 d0))] at d1

theorem w249451 [Algebra K L] [Algebra F B] (φ : B →+* L) {S : Set B} (hc : ∀ c, IsAlgebraic K (φ (algebraMap F B c))) (hS : ∀ x ∈ S, IsAlgebraic K (φ x))
    {x : B} (hx : IsAlgebraic (adjoin F S) x) : IsAlgebraic K (φ x) := by
  have al : ∀ a ∈ adjoin F S, IsAlgebraic K (φ a) := fun a ha => by
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap c => exact hc c
    | add x y _ _ a b => rw [map_add]; exact a.add b
    | inv x _ a => rw [map_inv₀]; exact a.inv
    | mul x y _ _ a b => rw [map_mul]; exact a.mul b
  let f : adjoin F S →+* algebraicClosure K L := (φ.comp (algebraMap (adjoin F S) B)).codRestrict _ fun a => mem_algebraicClosure_iff.2 (al a a.2)
  exact (IsAlgebraic.ringHom_of_comp_eq f φ hx f.injective (RingHom.ext fun _ => rfl)).restrictScalars K

theorem w817848 [Algebra F L] {E : IntermediateField F L} {x : L} (h : x ∈ E) : IsAlgebraic E x := isAlgebraic_algebraMap (⟨x, h⟩ : E)

theorem w018858 [Algebra F L] {S : Set L} {E : IntermediateField F L} (hE : E = adjoin F S) (x : P → E) (h : S ⊆ range fun i => (x i : L)) : adjoin F (range x) = ⊤ := by
  subst hE
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨a, ha⟩ := a
  induction ha using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := h hy
    exact subset_adjoin _ _ ⟨i, rfl⟩
  | algebraMap c => exact IntermediateField.algebraMap_mem (adjoin F (range x)) c
  | add x y _ _ a b => exact add_mem (a trivial) (b trivial)
  | inv x _ a => exact inv_mem (a trivial)
  | mul x y _ _ a b => exact mul_mem (a trivial) (b trivial)

theorem w349861 [Algebra F L] [Finite P] {ρ : P → L} {E : IntermediateField F L} (hE : E = adjoin F (range ρ)) : (⊤ : IntermediateField F E).FG := by
  subst hE
  rw [← w018858 rfl (fun i => (⟨ρ i, subset_adjoin F _ ⟨i, rfl⟩⟩ : adjoin F (range ρ))) subset_rfl]
  exact fg_adjoin_of_finite (finite_range _)

theorem w547571 [Algebra F L] {S : Set L} (h : adjoin F S = ⊤) : Algebra.IsAlgebraic (adjoin F S) L := ⟨fun _ => w817848 (h ▸ trivial)⟩

theorem w673750 {W : Type} [Field W] [Algebra k F] [Algebra k W] [Algebra k K] [Algebra F K] [Algebra W K] [IsScalarTower k F K] [IsScalarTower k W K] {n : ℕ} {s : Fin n → F}
    (tb : IsTranscendenceBasis k s) (w465623 : AlgebraicIndependent W (algebraMap F K ∘ s)) (top : adjoin F (range (algebraMap W K)) = ⊤) : Algebra.trdeg F K = Algebra.trdeg k W := by
  have a1 : ∀ d : k, IsAlgebraic (adjoin W (range (algebraMap F K ∘ s))) (algebraMap F K (algebraMap k F d)) := fun d => w817848 (by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k W K]; exact IntermediateField.algebraMap_mem _ _)
  have a2 : ∀ y ∈ range s, IsAlgebraic (adjoin W (range (algebraMap F K ∘ s))) (algebraMap F K y) :=
    forall_mem_range.2 fun i => w817848 (subset_adjoin W (range (algebraMap F K ∘ s)) ⟨i, rfl⟩)
  have a3 : ∀ c : F, IsAlgebraic (adjoin W (range (algebraMap F K ∘ s))) (RingHom.id K (algebraMap F K c)) := fun c =>
    w249451 (algebraMap F K) a1 a2 (tb.isAlgebraic_field.isAlgebraic c)
  have w560602 : ∀ y ∈ range (algebraMap W K), IsAlgebraic (adjoin W (range (algebraMap F K ∘ s))) (RingHom.id K y) :=
    forall_mem_range.2 fun c => w817848 (IntermediateField.algebraMap_mem _ c)
  have al : Algebra.IsAlgebraic (adjoin W (range (algebraMap F K ∘ s))) K := ⟨fun x => w249451 (RingHom.id K) a3 w560602 ((w547571 top).isAlgebraic x)⟩
  have w995763 : IsTranscendenceBasis W (algebraMap F K ∘ s) := w465623.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 al)
  have e := (trdeg_add_eq k F (A := K)).trans (trdeg_add_eq k W (A := K)).symm
  rw [← tb.cardinalMk_eq_trdeg, ← w995763.cardinalMk_eq_trdeg, Cardinal.mk_fin, add_comm] at e
  exact (Cardinal.add_nat_inj n).1 e

theorem v456095 [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {S : Set L} {W : IntermediateField k L} {E : IntermediateField F L}
    (hW : W = adjoin k S) (hE : E = adjoin F S) {n : ℕ} {s : Fin n → F} (tb : IsTranscendenceBasis k s) (w465623 : AlgebraicIndependent W (algebraMap F L ∘ s)) :
    ∃ j : W →ₐ[k] E, adjoin F (range j) = ⊤ ∧ Algebra.trdeg F E = Algebra.trdeg k W := by
  subst hW hE
  have le : adjoin k S ≤ (adjoin F S).restrictScalars k := adjoin_le_iff.2 (subset_adjoin F S)
  let j₀ : adjoin k S →+* adjoin F S := (algebraMap (adjoin k S) L).codRestrict _ fun a => le a.2
  let j : adjoin k S →ₐ[k] adjoin F S := { j₀ with commutes' := fun _ => rfl }
  have top : adjoin F (range j) = ⊤ := w018858 rfl j fun y hy => ⟨⟨y, subset_adjoin k S hy⟩, rfl⟩
  let _i := j₀.toAlgebra
  have _i : IsScalarTower k (adjoin k S) (adjoin F S) := .of_algebraMap_eq fun _ => rfl
  exact ⟨j, top, w673750 tb (AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id _) (algebraMap (adjoin F S) L) w465623 Function.injective_id (RingHom.ext fun _ => rfl)) top⟩

theorem v036057 [Algebra k K] [Fintype ι] {t : ι → K} (tb : IsTranscendenceBasis k t) (A : Set ι) : ∃ (E : IntermediateField k K) (n : ℕ) (s : Fin n → E) (e : Fin n ≃ A),
    (∀ i, (s i : K) = t (e i)) ∧ adjoin k (range s) = ⊤ ∧ IsTranscendenceBasis k s ∧ IsTranscendenceBasis E fun i : ↥Aᶜ => t i := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  let s : Fin n → adjoin k (t '' A) := fun i => ⟨t (e.symm i), subset_adjoin _ _ ⟨_, (e.symm i).2, rfl⟩⟩
  have top : adjoin k (range s) = ⊤ := w018858 rfl s (by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨e ⟨i, hi⟩, by simp [s]⟩)
  have w465623 : AlgebraicIndependent k s := .of_comp (adjoin k (t '' A)).val (tb.1.comp (fun i => (e.symm i : ι)) (Subtype.val_injective.comp e.symm.injective))
  have w760190 : AlgebraicIndependent (adjoin k (t '' A)) fun i : ↥Aᶜ => t i := algebraicIndependent_adjoin_iff.2 (tb.1.adjoin_of_disjoint disjoint_compl_right)
  refine ⟨_, n, s, e.symm, fun _ => rfl, top, w465623.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 (w547571 top)),
    w760190.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun x => w249451 (.id K) (fun c => w817848 ?_) (forall_mem_range.2 fun i => w817848 ?_) (tb.isAlgebraic_field.isAlgebraic x)⟩)⟩
  · exact IntermediateField.algebraMap_mem _ (algebraMap k (adjoin k (t '' A)) c)
  · by_cases h : i ∈ A
    · exact IntermediateField.algebraMap_mem _ (⟨t i, subset_adjoin _ _ ⟨i, h, rfl⟩⟩ : adjoin k (t '' A))
    · exact subset_adjoin _ _ ⟨⟨i, h⟩, rfl⟩

theorem v749107 [Algebra F K] [Algebra F L] {r : ℕ} {ψ : Fin r → K} (top : adjoin F {a | ∃ i i', a = ψ i / ψ i'} = ⊤) (E : IntermediateField F L) (φ : K →ₐ[F] L)
    (A : Matrix (Fin r) (Fin r) L) (hA : ∀ a b, A a b ∈ E) (c : L) (ν : Fin r → L) (hν : ∀ a, ν a ∈ E) (e : φ ∘ ψ = c • A.mulVec ν) : φ.fieldRange ≤ E := by
  rw [AlgHom.fieldRange_eq_map, ← top, map_le_iff_le_comap, adjoin_le_iff]
  rintro _ ⟨i, i', rfl⟩
  have u : ∀ i, A.mulVec ν i ∈ E := fun i => show ∑ j, A i j * ν j ∈ E from sum_mem fun j _ => mul_mem (hA i j) (hν j)
  have v : ∀ i, φ (ψ i) = c * A.mulVec ν i := fun i => congrFun e i
  show φ (ψ i / ψ i') ∈ E
  rw [map_div₀, v, v]
  by_cases z : c = 0
  · simp [z]
  · rw [mul_div_mul_left _ _ z]; exact div_mem (u i) (u i')

theorem v759039 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a p q h : Γ} (l : h ≤ q) (q0 : q ≠ 0) : (a * (p * q))⁻¹ * h ≤ (a * p)⁻¹ :=
  (mul_le_mul' le_rfl l).trans_eq (by rw [← mul_assoc, mul_inv, inv_mul_cancel_right₀ q0])

theorem v797047 [Fintype ι] {r : ℕ} (α : B →+* L) (f : ι → Fin r → Fin r → B) (f' : ι → Fin r → Fin r → L) (h : ∀ l a b, α (f l a b) = f' l a b) :
    α (∏ l, (Matrix.of fun a b => f l a b).det) = ∏ l, (Matrix.of fun a b => f' l a b).det := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => (α.map_det _).trans (congrArg _ (Matrix.ext fun a b => h l a b))

theorem v602423 {s r : ℕ} (hs : 2 ≤ s) (hr : 0 < r) : Nonempty (Option (Fin r) ↪ Fin s × Fin r) :=
  Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; nlinarith)

theorem w661896 [Fintype ι] (X G : L) {u : L} (a : ι → L) {v : ι → L} (u0 : u ≠ 0) (v0 : ∀ l, v l ≠ 0) :
    (u * ∏ l, v l)⁻¹ * (X * (∏ l, a l * v l) * (G * u)) = X * (∏ l, a l) * G := by
  have : ∏ l, v l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => v0 l
  rw [Finset.prod_mul_distrib]
  field_simp

def v641011 {Λ S T : Type} (l : Λ) : S × T ↪ (Λ × S) × T := ⟨fun p => ((l, p.1), p.2), fun _ _ h => Prod.ext (congrArg (·.1.2) h) (congrArg (·.2) h)⟩
def v057790 {Λ S T : Type} (π : Λ → Equiv.Perm (S × T)) : Equiv.Perm ((Λ × S) × T) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongrRight π).trans (Equiv.prodAssoc _ _ _).symm)
theorem w415180 {Λ S T X : Type} (π : Λ → Equiv.Perm (S × T)) (f : (Λ × S) × T → X) (l : Λ) : (f ∘ v057790 π) ∘ v641011 l = (f ∘ v641011 l) ∘ π l := rfl
end w803620.w217887
