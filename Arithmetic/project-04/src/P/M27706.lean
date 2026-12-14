import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w232366
open IntermediateField Set Filter Submodule
open scoped Pointwise
variable {k F L K ι κ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L]

theorem w413469 (W : IntermediateField F L) (x : ι → W) (h : W ≤ adjoin F (range (Subtype.val ∘ x))) : adjoin F (range x) = ⊤ :=
  eq_top_iff.2 fun a _ => (mem_lift a).1 (by rw [lift_adjoin, ← range_comp]; exact h a.2)
theorem w225328 (S : Finset L) : (⊤ : IntermediateField F (adjoin F (S : Set L))).FG := by
  rw [← w413469 (adjoin F (S : Set L)) (fun s : S => ⟨s, subset_adjoin _ _ s.2⟩) (adjoin.mono _ _ _ fun s m => ⟨⟨s, m⟩, rfl⟩)]
  exact fg_adjoin_of_finite (finite_range _)
theorem v460242 (f : (⊤ : IntermediateField F L).FG) {s : ι → L} (b : IsTranscendenceBasis F s) : FiniteDimensional (adjoin F (range s)) L :=
  have := fg_top_iff.1 f
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType (adjoin F (range s)) L := .of_comp F _ L
  Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem v343061 (f : (⊤ : IntermediateField F L).FG) {t : Finset L} (b : IsTranscendenceBasis F (Subtype.val : t → L)) :
    ∃ (W : IntermediateField F L) (n : ℕ) (s : Fin n → W), AlgebraicIndependent F s ∧ adjoin F (range s) = ⊤ ∧ FiniteDimensional W L := by
  obtain ⟨s, bs⟩ : ∃ s : Fin t.card → L, IsTranscendenceBasis F s := ⟨_, b.comp_equiv t.equivFin.symm⟩
  obtain ⟨s', e⟩ : ∃ s' : Fin t.card → adjoin F (range s), (adjoin F (range s)).val ∘ s' = s := ⟨fun i => ⟨s i, subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  exact ⟨_, _, s', .of_comp (adjoin F (range s)).val (by rw [e]; exact bs.1), w413469 _ _ (congrArg (fun y => adjoin F (range y)) e).ge, v460242 f bs⟩
theorem pull (W : IntermediateField F L) {x : ι → W} {w : κ → W} {w' : κ → L} {θ : W} {n e N : ℕ}
    (h : span F {θ.1} * span F (range (W.val ∘ x)) ^ n ≤ span F (range w') ^ e * span F (range (W.val ∘ x)) ^ N) (q : ∀ J, W.val (w J) = w' J) :
    span F {θ} * span F (range x) ^ n ≤ span F (range w) ^ e * span F (range x) ^ N := by
  obtain rfl : W.val ∘ w = w' := funext q
  rw [← map_le_map_iff_of_injective (f := W.val.toLinearMap) Subtype.val_injective]
  simp only [Submodule.map_mul, Submodule.map_pow, map_span, image_singleton, ← range_comp]
  exact h

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L]
theorem w844369 [FiniteDimensional k F] (f : (⊤ : IntermediateField F L).FG) : (⊤ : IntermediateField k L).FG :=
  have := fg_top_iff.1 f
  fg_top_iff.2 (.comp k F L)
theorem w700363 [Algebra.IsAlgebraic k F] {O : ValuationSubring L} (o : ∀ c : k, algebraMap k L c ∈ O) (c : F) : algebraMap F L c ∈ O := by
  obtain ⟨χ, h, z⟩ := (Algebra.IsIntegral.isIntegral (R := k) c).algebraMap (B := L)
  obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (x := algebraMap F L c) ⟨χ.map ((algebraMap k L).codRestrict O o), h.map _, by rw [Polynomial.eval₂_map]; exact z⟩
  exact e ▸ y.2
section
variable (k)
omit [Algebra k L] [IsScalarTower k F L]
theorem w649606 (c : F) : ∀ᶠ S : Finset F in atTop, c ∈ adjoin k (S : Set F) := (eventually_ge_atTop {c}).mono fun _ h => subset_adjoin _ _ (h (Finset.mem_singleton_self c))
theorem w473680 {T : Set L} {a : L} (h : a ∈ adjoin F T) : ∀ᶠ S : Finset F in atTop, a ∈ adjoin (adjoin k (S : Set F)) T := by
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => exact .of_forall fun _ => subset_adjoin _ _ hx
  | algebraMap c => exact (w649606 k c).mono fun S m => IntermediateField.algebraMap_mem _ (⟨c, m⟩ : adjoin k (S : Set F))
  | add x y _ _ p q => exact (p.and q).mono fun _ m => add_mem m.1 m.2
  | inv x _ p => exact p.mono fun _ m => inv_mem m
  | mul x y _ _ p q => exact (p.and q).mono fun _ m => mul_mem m.1 m.2
theorem w481299 {T : Set L} {a : L} (h : a ∈ span F T) : ∀ᶠ S : Finset F in atTop, a ∈ span (adjoin k (S : Set F)) T := by
  induction h using span_induction with
  | mem x hx => exact .of_forall fun _ => subset_span hx
  | zero => exact .of_forall fun _ => zero_mem _
  | add x y _ _ p q => exact (p.and q).mono fun _ m => add_mem m.1 m.2
  | smul c x _ p => exact (p.and (w649606 k c)).mono fun S m => Submodule.smul_mem _ (⟨c, m.2⟩ : adjoin k (S : Set F)) m.1
theorem w376445 [Finite ι] {x : ι → L} {w : κ → L} {θ : L} {n e N : ℕ} (h : span F {θ} * span F (range x) ^ n ≤ span F (range w) ^ e * span F (range x) ^ N) :
    ∀ᶠ S : Finset F in atTop, span (adjoin k (S : Set F)) {θ} * span _ (range x) ^ n ≤ span _ (range w) ^ e * span _ (range x) ^ N := by
  have f : ∀ n, (range x ^ n).Finite := fun n => by
    induction n with
    | zero => exact finite_singleton 1
    | succ n ih => rw [pow_succ]; exact ih.mul (finite_range x)
  simp only [span_pow, span_mul_span, span_le] at h ⊢
  exact (eventually_all_finite ((finite_singleton θ).mul (f n))).2 fun a m => w481299 k (h m)
end

variable [Algebra k K]
theorem gen (j : K →ₐ[k] L) {T : Set K} (h : adjoin k T = ⊤) (W : IntermediateField F L) (m : ∀ t ∈ T, j t ∈ W) (a : K) : j a ∈ W :=
  (adjoin_le_iff (T := (W.restrictScalars k).comap j)).2 m (h.ge trivial)
theorem w953822 {j : K →ₐ[k] L} (h : adjoin F (range j) = ⊤) (f : (⊤ : IntermediateField k K).FG) : (⊤ : IntermediateField F L).FG := by
  obtain ⟨T, e⟩ := f
  rw [← top_le_iff.1 (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (gen j e (adjoin F (j '' T)) fun t m => subset_adjoin _ _ ⟨t, m, rfl⟩))))]
  exact fg_adjoin_of_finite (T.finite_toSet.image _)
theorem w933174 {j : K →ₐ[k] L} (h : adjoin F (range j) = ⊤) : Algebra.trdeg F L ≤ Algebra.trdeg k K := by
  have := isAlgebraic_adjoin_iff_top.1 (⟨fun x => isAlgebraic_algebraMap (⟨x, h.ge trivial⟩ : adjoin F (range j))⟩ : Algebra.IsAlgebraic (adjoin F (range j)) L)
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := F) (range j)
  choose w hw using fun x : t => a x.2
  refine b.cardinalMk_eq_trdeg.ge.trans (AlgebraicIndependent.of_comp j (x := w) ?_).cardinalMk_le_trdeg
  rw [show j ∘ w = Subtype.val from funext hw]
  exact b.1.restrictScalars (algebraMap k F).injective
theorem v121055 (j : K →ₐ[k] L) {z : ι → K} (hz : IsTranscendenceBasis k z) (hy : AlgebraicIndependent F (j ∘ z)) (F₀ : IntermediateField k F) :
    ∃ (W : IntermediateField F₀ L) (j₀ : K →ₐ[k] W), adjoin F₀ (range j) = W ∧ (∀ a, (j₀ a : L) = j a) ∧ adjoin F₀ (range j₀) = ⊤ ∧ Algebra.trdeg F₀ W = Algebra.trdeg k K := by
  let j₀ : K →ₐ[k] adjoin F₀ (range j) :=
    { (j : K →+* L).codRestrict (adjoin F₀ (range j)) fun a => subset_adjoin _ _ ⟨a, rfl⟩ with commutes' := fun c => Subtype.ext (j.commutes c) }
  have t : adjoin F₀ (range j₀) = ⊤ := w413469 _ _ le_rfl
  exact ⟨_, j₀, rfl, fun _ => rfl, t, (w933174 t).antisymm (hz.cardinalMk_eq_trdeg.ge.trans
    (AlgebraicIndependent.of_comp (adjoin F₀ (range j)).val (x := j₀ ∘ z) (hy.restrictScalars (algebraMap F₀ F).injective)).cardinalMk_le_trdeg)⟩
variable (k) in
theorem v418731 [CharZero k] [FiniteDimensional k F] [Algebra K L] [IsScalarTower k K L] (h : adjoin F (range (algebraMap K L)) = ⊤) : Algebra.IsAlgebraic K L ∧
    ∃ (θ : L) (χ : Polynomial K), adjoin K {θ} = ⊤ ∧ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → χ.Monic ∧ Polynomial.aeval θ χ = 0 ∧
      (∀ n, algebraMap K L (χ.coeff n) ∈ O) ∧ O.valuation (Polynomial.aeval θ χ.derivative) = 1 := by
  obtain ⟨α, e⟩ := Field.exists_primitive_element k F
  have i : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have t : adjoin K {algebraMap F L α} = ⊤ := eq_top_iff.2 fun a _ => by
    have m : a ∈ adjoin F (range (algebraMap K L)) := h.ge trivial
    induction m using IntermediateField.adjoin_induction with
    | mem x hx => exact hx.elim fun c q => q ▸ IntermediateField.algebraMap_mem _ c
    | algebraMap c => exact gen (IsScalarTower.toAlgHom k F L) e _ (fun t m => by rw [show t = α from m]; exact mem_adjoin_simple_self K _) c
    | add x y _ _ p q => exact add_mem (p trivial) (q trivial)
    | inv x _ p => exact inv_mem (p trivial)
    | mul x y _ _ p q => exact mul_mem (p trivial) (q trivial)
  refine ⟨⟨fun a => mem_algebraicClosure_iff.1 ((t.ge.trans (adjoin_simple_le_iff.2 (mem_algebraicClosure_iff'.2 (i.algebraMap (B := L)).tower_top))) trivial)⟩,
    _, (minpoly k α).map (algebraMap k K), t, fun O o => ⟨(minpoly.monic i).map _, ?_, fun n => ?_, ?_⟩⟩
  · rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, minpoly.aeval, _root_.map_zero]
  · rw [Polynomial.coeff_map, ← IsScalarTower.algebraMap_apply]
    exact o _
  · rw [Polynomial.derivative_map, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
    have n := (Algebra.IsSeparable.isSeparable k α).aeval_derivative_ne_zero (minpoly.aeval k α)
    have := (O.valuation_le_one_iff _).2 (w700363 o (Polynomial.aeval α (minpoly k α).derivative)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 n)))] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (w700363 o _)) this
end w803620.w232366
