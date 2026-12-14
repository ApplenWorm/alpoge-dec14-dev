import P.M87254

set_option autoImplicit false
noncomputable section
namespace w258468.w840271.C
open IntermediateField Set Submodule w803620 w740347.w196953.J
variable {k K M Ω L σ : Type} [Field k] [Field K] [Field M] [Field Ω] [Field L] [Algebra k K]
theorem w023408 [Fintype σ] [DecidableEq σ] {D E : σ → Derivation k K K} {c g : K} {O : ValuationSubring K} {m : ℕ} {γ : O.ValueGroup} (c0 : c ≠ 0) (h : ∀ u, w707046 D u = c * w707046 E u) :
    w588642 D O m (g * c ^ m) γ ↔ w588642 E O m g γ := exists_congr fun u => and_congr_right fun _ => by
  rw [h, map_mul, map_mul, map_pow, mul_pow, mul_left_comm, mul_comm, mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)]
theorem den {U : ℕ → Submodule k K} (o : 1 ∈ U 0) (m : ∀ c c', U c * U c' ≤ U (c + c')) {w : ℕ} (g : adjoin k {a | ∃ g ∈ (U w : Set K), ∃ g' ∈ (U w : Set K), a = g / g'} = ⊤) {ι : Type} (x : ι → K)
    (s : Finset ι) : ∃ w q, q ≠ 0 ∧ q ∈ U w ∧ ∀ i ∈ s, q * x i ∈ U w := by
  have mm : ∀ {c c' a b e}, a ∈ U c → b ∈ U c' → e = a * b → e ∈ U (c + c') := fun p q r => r ▸ m _ _ (mul_mem_mul p q)
  have one : ∀ a, ∃ w q, q ≠ 0 ∧ q ∈ U w ∧ q * a ∈ U w := fun a => by
    have z : ∃ w q, q ≠ 0 ∧ q ∈ U w ∧ q * 0 ∈ U w := ⟨0, 1, one_ne_zero, o, by simp⟩
    induction (g.ge mem_top : a ∈ adjoin k _) using adjoin_induction with
    | mem a h =>
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      by_cases q0 : q = 0
      · rwa [q0, div_zero]
      · exact ⟨w, q, q0, hq, by rwa [mul_div_cancel₀ _ q0]⟩
    | algebraMap c => exact ⟨0, 1, one_ne_zero, o, by rw [mul_comm, ← Algebra.smul_def]; exact smul_mem _ _ o⟩
    | add a b _ _ p q =>
      obtain ⟨c, p, p0, p1, p2⟩ := p
      obtain ⟨c', q, q0, w087246, w105579⟩ := q
      exact ⟨_, p * q, mul_ne_zero p0 q0, mm p1 w087246 rfl, by rw [mul_add]; exact add_mem (mm p2 w087246 (by ring)) (mm p1 w105579 (by ring))⟩
    | inv a _ p =>
      obtain ⟨c, p, p0, p1, p2⟩ := p
      by_cases a0 : a = 0
      · rwa [a0, inv_zero]
      · exact ⟨c, p * a, mul_ne_zero p0 a0, p2, by rwa [mul_inv_cancel_right₀ a0]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, p, p0, p1, p2⟩ := p
      obtain ⟨c', q, q0, w087246, w105579⟩ := q
      exact ⟨_, p * q, mul_ne_zero p0 q0, mm p1 w087246 rfl, mm p2 w105579 (by ring)⟩
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, one_ne_zero, o, by simp⟩
  | cons i s n h =>
    obtain ⟨c, p, p0, p1, p2⟩ := one (x i)
    obtain ⟨c', q, q0, w087246, w105579⟩ := h
    exact ⟨_, p * q, mul_ne_zero p0 q0, mm p1 w087246 rfl, (Finset.forall_mem_cons n _).2 ⟨mm p2 w087246 (by ring), fun j l => mm p1 (w105579 j l) (by ring)⟩⟩
theorem w825663 {ι : Type} [Fintype ι] {O : ValuationSubring L} {x : ι → L} {q G : L} {α β : O.ValueGroup} {d : ℕ} (a : O.valuation q ≤ α) (b : ∀ i, O.valuation (q * x i) ≤ α)
    (h : O.valuation G ≤ β * ht x O ^ d) : O.valuation (q ^ d * G) ≤ β * α ^ d := by
  obtain ⟨u, m, -, e⟩ := w549013 (b := x) (O := O)
  have : O.valuation q * ht x O ≤ α := by
    rw [← e, ← map_mul]
    obtain rfl | ⟨i, rfl⟩ := m
    exacts [by rwa [mul_one], b i]
  rw [map_mul, map_pow]
  exact (mul_le_mul_right h _).trans (by rw [mul_left_comm, ← mul_pow]; exact mul_le_mul_right (pow_le_pow_left' this d) _)
section
variable [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
theorem w953822 (j : K →ₐ[k] L) (f : v021549 k K) (h : adjoin Ω (range j) = ⊤) : v021549 Ω L := by
  obtain ⟨T, e⟩ := f
  refine IntermediateField.fg_def.2 ⟨j '' T, T.finite_toSet.image j, eq_top_iff.2 (h.ge.trans (adjoin_le_iff.2 ?_))⟩
  rintro _ ⟨a, rfl⟩
  exact (adjoin_le_iff.2 (subset_adjoin Ω _) : adjoin k (j '' T) ≤ (adjoin Ω (j '' T)).restrictScalars k) (adjoin_map k _ j ▸ ⟨a, e.ge trivial, rfl⟩)
theorem w526732 [CharZero k] [Fintype σ] [DecidableEq σ] (j : K →ₐ[k] L) {z : σ → K} {D : σ → Derivation k K K} (f : w387038 z D) {Y : σ → L} {D' : σ → Derivation Ω L L} (f' : w387038 Y D')
    (h : ∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, Y i = c • j (z i) + algebraMap Ω L c') (u : σ → K) : ∃ ω ≠ (0 : Ω), w707046 D' (j ∘ u) = algebraMap Ω L ω * j (w707046 D u) := by
  choose c c0 c' e using h
  have := f.v709014
  refine ⟨∏ i, (c i)⁻¹, Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (c0 i), (w375084 f.dual j (fun a => (D' a).restrictScalars k) u).trans (congrArg (· * _) ?_)⟩
  rw [map_prod, ← Matrix.det_diagonal]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  have := f'.dual a b
  rw [e, map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, Algebra.smul_def, ← eq_inv_mul_iff_mul_eq₀ ((map_ne_zero _).2 (c0 b))] at this
  refine this.trans ?_
  by_cases q : a = b <;> simp [q]
variable [Algebra K M] [Algebra k M]
theorem v439092 {K' : Type} [Field K'] [Algebra Ω K'] [Algebra K' L] [IsScalarTower Ω K' L] (j : M →ₐ[k] L) {j' : K → K'} (h : ∀ g, algebraMap K' L (j' g) = j (algebraMap K M g))
    {R : ℕ → Submodule k K} {R' : ℕ → Submodule Ω K'} (e : ∀ a, R' a = span Ω (j' '' R a)) (y : M) (c : ℕ) :
    span Ω {f | ∃ a ≤ c, ∃ g ∈ R' a, f = algebraMap K' L g * j y ^ a} = span Ω (j '' span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨a, l, g, m, rfl⟩
    rw [e] at m
    induction m using span_induction with
    | mem _ p =>
      obtain ⟨g, m, rfl⟩ := p
      exact subset_span ⟨_, subset_span ⟨a, l, g, m, rfl⟩, by rw [map_mul, map_pow, h]⟩
    | zero => simp
    | add _ _ _ _ p q => rw [map_add, add_mul]; exact add_mem p q
    | smul r _ _ p => rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc, ← Algebra.smul_def]; exact smul_mem _ r p
  · rintro _ ⟨f, m, rfl⟩
    induction m using span_induction with
    | mem _ p =>
      obtain ⟨a, l, g, m, rfl⟩ := p
      exact subset_span ⟨a, l, j' g, e a ▸ subset_span ⟨g, m, rfl⟩, by rw [map_mul, map_pow, h]⟩
    | zero => simp
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | smul r _ _ p => rw [map_smul]; exact smul_of_tower_mem _ r p
theorem v121055 [IsScalarTower k K M] (j : M →ₐ[k] L) {y : M} {z : σ → K} (w317680 : IsTranscendenceBasis k z) (top : adjoin K {y} = ⊤) (fr : adjoin Ω (range j) = ⊤) (w465623 : AlgebraicIndependent Ω (j ∘ algebraMap K M ∘ z)) :
    ∃ (K' : IntermediateField Ω L) (j' : K →ₐ[k] K'), v810589 Ω j' ∧ IsTranscendenceBasis Ω (j' ∘ z) ∧ (∀ g, algebraMap K' L (j' g) = j (algebraMap K M g)) ∧ adjoin K' {j y} = ⊤ := by
  let K' := adjoin Ω (range (j ∘ algebraMap K M))
  let j' : K →ₐ[k] K' := ⟨((j : M →+* L).comp (algebraMap K M)).codRestrict K' fun g => subset_adjoin _ _ ⟨g, rfl⟩, fun c =>
    Subtype.ext ((congrArg j (IsScalarTower.algebraMap_apply k K M c).symm).trans (j.commutes c))⟩
  have t : adjoin Ω (range j') = ⊤ := lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  have e : K'.val ∘ (j' ∘ z) = j ∘ algebraMap K M ∘ z := funext fun _ => rfl
  have b : IsTranscendenceBasis Ω (j' ∘ z) := (AlgebraicIndependent.of_comp (x := j' ∘ z) K'.val (by rw [e]; exact w465623)).isTranscendenceBasis_iff_isAlgebraic.2 (w897264.v784864 j' w317680 t)
  refine ⟨K', j', ⟨t, b.cardinalMk_eq_trdeg.symm.trans w317680.cardinalMk_eq_trdeg⟩, b, fun _ => rfl, restrictScalars_injective Ω (eq_top_iff.2 (fr.ge.trans (adjoin_le_iff.2 ?_)))⟩
  rintro _ ⟨a, rfl⟩
  refine (Subfield.closure_le (t := (adjoin K' {j y}).toSubfield.comap (j : M →+* L))).2 ?_ (top.ge trivial : a ∈ adjoin K {y})
  rintro _ (⟨g, rfl⟩ | rfl)
  exacts [(adjoin K' {j y}).algebraMap_mem (j' g), mem_adjoin_simple_self K' _]
end
open Polynomial in
theorem w281695 [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Fintype σ] {y : M} {z : σ → K} (w317680 : IsTranscendenceBasis k z) (ge : v775441 k K) (top : adjoin K {y} = ⊤)
    (tb : IsTranscendenceBasis k (Option.elim · y (algebraMap K M ∘ z))) : v775441 k M := fun a h => by
  have tr : Transcendental K y := (w897272.w580646 tb w317680.isAlgebraic_field (y := fun _ : Unit => y) (by
    rintro _ ⟨_ | i, rfl⟩
    exacts [Algebra.subset_adjoin ⟨(), rfl⟩, Subalgebra.algebraMap_mem _ _]) (by simp [add_comm])).1.transcendental ()
  let _ : Algebra K[X] M := (aeval y).toRingHom.toAlgebra
  have : IsScalarTower K K[X] M := .of_algebraMap_eq fun c => (aeval_C y c).symm
  have : FaithfulSMul K[X] M := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 tr)
  have : IsFractionRing K[X] M := .of_field _ _ fun x => (mem_adjoin_simple_iff K x).1 (top.ge mem_top)
  have h' := h.tower_top K
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h'.isIntegral.tower_top : IsIntegral K[X] a)
  have d : p.natDegree = 0 := by_contra fun n => tr.aeval p n (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 fun z => n (by rw [z, natDegree_zero]))) h'
  rw [eq_C_of_natDegree_eq_zero d, show algebraMap K[X] M (C _) = algebraMap K M _ from aeval_C y _] at h ⊢
  obtain ⟨c, e⟩ := mem_bot.1 (ge _ ((isAlgebraic_algebraMap_iff (algebraMap K M).injective).1 h))
  exact mem_bot.2 ⟨c, by rw [← e, ← IsScalarTower.algebraMap_apply]⟩
theorem v048702 (ι σ : Type) : ∃ e : {i : Option ι ⊕ σ // i ≠ .inl none} ≃ ι ⊕ σ, ∀ b, (e.symm b).1 = b.map some id :=
  ⟨(Equiv.ofBijective (fun b : ι ⊕ σ => (⟨b.map some id, by cases b <;> simp⟩ : {i : Option ι ⊕ σ // i ≠ .inl none})) ⟨fun a b e => by
    have := congrArg Subtype.val e
    cases a <;> cases b <;> simp_all, by
    rintro ⟨(_ | i) | i, n⟩
    exacts [absurd rfl n, ⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]⟩).symm, fun _ => rfl⟩
theorem w657628 (w676138 : w846000) (w072722 : w243048) {Q F τ κ β : Type} [Field Q] [CharZero Q] [CharZero k] [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Algebra k Ω] [Algebra Ω L] [Algebra k L]
    [IsScalarTower k Ω L] [Algebra Q Ω] [Algebra Q L] [IsScalarTower Q Ω L] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {Y : σ → K} {E : σ → Derivation k K K} (w864189 : w387038 Y E) {z : τ → F} (w317680 : IsTranscendenceBasis k z) {v : κ → K} {w385141 : κ → Derivation F K K} (w600593 : w387038 v w385141) {j : K →ₐ[k] L} (fr : v810589 Ω j)
    {t : β → Ω} (tt : IsTranscendenceBasis Q t) {ξ : τ → L} (hξ : ∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c')
    {w760503 : β ⊕ τ ⊕ κ → Derivation Q L L} (w269027 : w387038 (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ v))) w760503) : ∃ (c : K) (E' : σ → Derivation Ω L L), c ≠ 0 ∧ w387038 (j ∘ Y) E' ∧
      (∀ O, w927134 F O → ∀ m g, w588642 E O m g 1 → w588642 w385141 O m (g * c ^ m) 1) ∧ ∀ (U : ValuationSubring L) (y : K) (r : Ω), r ≠ 0 → w927134 Ω U → (∀ g, w588642 E' U 1 g 1 → U.valuation g ≤ U.valuation (j y ^ 2)⁻¹) →
        ∀ g, w588642 w760503 U 1 g 1 → U.valuation g ≤ U.valuation ((algebraMap Ω L r)⁻¹ * j ((y ^ 2)⁻¹ * c)) := by
  have := w684624 k Ω
  have fL := v021549.top Ω w269027.fg
  have w148793 := w398686 w317680 w600593.tb
  obtain ⟨e⟩ : Nonempty (σ ≃ τ ⊕ κ) := Cardinal.eq.1 (w864189.tb.cardinalMk_eq_trdeg.trans w148793.cardinalMk_eq_trdeg.symm)
  obtain ⟨D₀, f₀, -⟩ := (w676138 k K w864189.fg _ _ (w148793.comp_equiv e)).1
  obtain ⟨c0, hc0⟩ := (w676138 k K w864189.fg _ _ w864189.tb).2 _ D₀ f₀
  have ev : (Sum.elim (algebraMap F K ∘ z) v ∘ e) ∘ (Function.Embedding.inr.trans e.symm.toEmbedding) = v :=
    funext fun i => congrArg (Sum.elim (algebraMap F K ∘ z) v) (e.apply_symm_apply (.inr i))
  have r₀ := (w072722 k F K _ κ _ D₀ w385141 (Function.Embedding.inr.trans e.symm.toEmbedding) f₀ (by rw [ev]; exact w600593) fun i h => by
    obtain ⟨b | b, rfl⟩ := e.symm.surjective i
    · rw [Function.comp_apply, e.apply_symm_apply]; exact ⟨_, rfl⟩
    · exact absurd ⟨b, rfl⟩ h).2
  have w963134 : IsTranscendenceBasis Ω (Sum.elim ξ (j ∘ v)) := w897272.w580646 w269027.tb tt.isAlgebraic_field (by
    rintro _ ⟨i | i, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨i, rfl⟩]) (by rw [Fintype.card_sum (α := β), add_comm])
  obtain ⟨w764856, w778375, -⟩ := (w676138 Ω L fL _ _ (w963134.comp_equiv e)).1
  have r₁ := (w072722 Q Ω L _ _ _ w760503 w764856 (e.toEmbedding.trans .inr) w269027 w778375 fun i h => by
    obtain b | b := i
    · exact ⟨_, rfl⟩
    · exact absurd ⟨e.symm b, congrArg Sum.inr (e.apply_symm_apply b)⟩ h).2
  have w210497 := (w897264.w774972 j w864189.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (w897264.v784864 j w864189.tb fr.1)
  obtain ⟨E', g', -⟩ := (w676138 Ω L fL _ _ w210497).1
  obtain ⟨ω, w322938, hω⟩ := w526732 j f₀ w778375 (fun i => by
    simp only [Function.comp_apply]
    obtain b | b := e i
    exacts [hξ b, ⟨1, one_ne_zero, 0, by simp⟩]) Y
  obtain ⟨c1, hc1⟩ := (w676138 Ω L fL _ _ w210497).2 _ w764856 w778375
  refine ⟨_, E', c0, g', fun U d m g h => (r₀ U d _ _ _).1 ((w023408 c0 (hc0 E w864189)).2 h), fun U y r w575353 d w571971 g h => ?_⟩
  have u1 : ∀ r : Ω, r ≠ 0 → U.valuation (algebraMap Ω L r) = 1 := fun r w575353 => (U.valuation_eq_one_iff ⟨_, d.2 r⟩).1
    (IsUnit.of_mul_eq_one ⟨_, d.2 r⁻¹⟩ (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [mul_inv_cancel₀ w575353]; exact map_one _))))
  have := w571971 (g / w707046 w764856 (j ∘ Y)) ((w023408 c1 (hc1 E' g')).1 (by rw [pow_one, div_mul_cancel₀ _ c1]; exact (r₁ U d _ _ _).1 h))
  rw [map_div₀, div_le_iff₀ (U.valuation.pos_iff.2 c1), hω, map_mul, u1 ω w322938, one_mul] at this
  rwa [map_mul, map_inv₀, u1 r w575353, inv_one, one_mul, map_mul j, map_inv₀, map_pow, map_mul]
theorem opt [Algebra K M] [Algebra Ω L] (j : M → L) (j' : K → Ω) (h : ∀ g, algebraMap Ω L (j' g) = j (algebraMap K M g)) (y : M) (z : σ → K) :
    (Option.elim · (j y) (algebraMap Ω L ∘ j' ∘ z)) = j ∘ (Option.elim · y (algebraMap K M ∘ z)) := funext fun o => by
  cases o with
  | none => rfl
  | some i => exact h _
theorem w072485 {O : ValuationSubring L} {φ : O →+* M} {ι : Type} {u : Option ι → L} {Y : σ → L} {s : ι → M} {Y' : σ → M} (hs : ∀ i, ∃ h, φ ⟨u (some i), h⟩ = s i) (hY : ∀ i, ∃ h, φ ⟨Y i, h⟩ = Y' i) :
    ∃ e : {i : Option ι ⊕ σ // i ≠ .inl none} ≃ ι ⊕ σ, ∀ i : {i : Option ι ⊕ σ // i ≠ .inl none}, ∃ h, φ ⟨Sum.elim u Y i.1, h⟩ = Sum.elim s Y' (e i) := by
  obtain ⟨ε, hε⟩ := v048702 ι σ
  refine ⟨ε, fun i => ?_⟩
  obtain ⟨b, rfl⟩ := ε.symm.surjective i
  refine w897272.w357954.1 ?_
  rw [hε, ε.apply_symm_apply]
  obtain b | b := b
  exacts [w897272.w357954.2 (hs b), w897272.w357954.2 (hY b)]
theorem w023841 {β τ : Type} [Fintype β] [DecidableEq β] [Fintype τ] [DecidableEq τ] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] [Algebra Ω L] {s : β → K} {ξ : τ → L} {v : Empty → L}
    {Δ : β ⊕ τ ⊕ Empty → Derivation Ω L L} {h : β ⊕ τ ⊕ Empty → L} (w766643 : h = Sum.elim (algebraMap K L ∘ s) (Sum.elim ξ v)) (f : w387038 h Δ) (w592866 : Function.Surjective (algebraMap K M)) {a Θ : M} (w774703 : Θ ≠ 0)
    {U : Submodule K L} {W : ℕ} (w492572 : 0 < W) (a0 : algebraMap M L a ≠ 0) (w959335 : ∀ γ : τ → ℕ, (∀ i, γ i ≤ 2 * W) → algebraMap M L a * ∏ i, ξ i ^ γ i ∈ U) (i : τ) : ∃ g, w707046 Δ h ≠ 0 ∧ g ^ W ∈ U ∧
      g ^ 1 * MvPolynomial.aeval h (1 : MvPolynomial _ Ω) / (∏ i, h i ^ (0 : β ⊕ τ ⊕ Empty →₀ ℕ) i) * (w707046 Δ h / ∏ i, h i) / algebraMap M L Θ ∈ U ∧
      ∀ V : Submodule K L, g * (w707046 Δ h / ∏ i, h i) / algebraMap M L Θ ∈ V → ξ i ∈ V := by
  subst w766643
  have sc : ∀ u : M, u ≠ 0 → ∀ (V : Submodule K L) b, algebraMap M L u * b ∈ V ↔ b ∈ V := fun u n V b => by
    obtain ⟨r, rfl⟩ := w592866 u
    rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    exact V.smul_mem_iff ((map_ne_zero _).1 n)
  have w630743 : w707046 Δ (Sum.elim (algebraMap K L ∘ s) (Sum.elim ξ v)) = 1 := (congrArg Matrix.det (Matrix.ext fun a b => (f.dual a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
  have x0 : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => f.tb.1.ne_zero (.inr (.inl i))
  have u0 : (algebraMap K M (∏ i, s i) * Θ)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero (algebraMap K L)).1 (f.tb.1.ne_zero (.inl i)))) w774703)
  have e : ξ i * (∏ i, ξ i) * (1 / ∏ i, Sum.elim (algebraMap K L ∘ s) (Sum.elim ξ v) i) / algebraMap M L Θ = algebraMap M L (algebraMap K M (∏ i, s i) * Θ)⁻¹ * ξ i := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, map_inv₀, map_mul, ← IsScalarTower.algebraMap_apply, map_prod]
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    field_simp
  have e1 : ∏ j, ξ j ^ (Pi.single i 1 : τ → ℕ) j = ξ i := by rw [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one]
  have l1 : ∀ j, (Pi.single i 1 : τ → ℕ) j ≤ 1 := fun j => by rw [Pi.single_apply]; split_ifs <;> simp
  have a0 := (map_ne_zero _).1 a0
  rw [w630743]
  refine ⟨ξ i * ∏ i, ξ i, one_ne_zero, ?_, ?_, fun V m => by rwa [e, sc _ u0] at m⟩
  · have := (sc a a0 _ _).1 (w959335 (fun j => ((Pi.single i 1 : τ → ℕ) j + 1) * W) fun j => Nat.mul_le_mul_right W (Nat.succ_le_succ (l1 j)))
    simpa only [pow_mul, Finset.prod_pow, pow_succ, Finset.prod_mul_distrib, e1] using this
  · simp only [pow_one, map_one, mul_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, div_one]
    rw [e, sc _ u0, ← e1]
    exact (sc a a0 _ _).1 (w959335 _ fun j => (l1 j).trans (by omega))
theorem w342267 [Algebra Ω L] {A : Set L} {g : L} (h : g ∈ span Ω A) : g ∈ adjoin Ω A := (span_le (p := (adjoin Ω A).toSubalgebra.toSubmodule)).2 (subset_adjoin _ _) h
end w258468.w840271.C
